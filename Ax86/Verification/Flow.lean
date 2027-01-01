import Ax86.Verification.Expressions

namespace Ax86.VC

/-- Each site checks both the chosen instruction boundary and all shorter
    prefixes against incremental fetch. The PC is checked on every visit. -/
structure Site where
  pc : Address
  bytes : List Word8
  packet : Packet
  cert : FetchCertificate [] bytes packet
  short : bytes.length ≤ 15

macro "ax86_decode" : tactic =>
  `(tactic| (repeat' first | exact FetchCertificate.last rfl |
    refine FetchCertificate.more rfl ?_))

def Site.present (i : Site) (s : State) :=
  s.eip = i.pc ∧ BytesAt s.memory i.pc i.bytes

theorem Site.fetch {i : Site} {s : State} (h : i.present s) :
    Ax86.fetch s.memory s.eip = .ok i.packet := by
  rw [h.1]; exact i.cert.fetch_ok h.2 i.short

/-- none runs the partial interpreter. some c picks a completion, once
    per instruction, so multiple reads never choose independently. -/
def prepare (s : State) (c : Option Choices) : State :=
  {s with flags := match c with
    | none => s.flags
    | some v => s.flags.complete v}

def taken (p : Packet) (s : State) : Bool :=
  match p.action with
  | .branch cc _ => condition s.flags cc == some true
  | _ => false

inductive Gap where
  | missing (pc : Address)
  | exhausted (pc : Address)
  | call (pc target : Address)
  deriving Repr

inductive Plan where
  | done
  | blocked (why : Gap)
  | node (site : Site) (edge : Bool → Plan)

def Plan.line (i : Site) (tail : Plan) := Plan.node i (fun _ => tail)

def Plan.append : Plan → Plan → Plan
  | .done, b => b
  | .blocked g, _ => .blocked g
  | .node i k, b => .node i (fun v => (k v).append b)

abbrev Graph := Address → Option Site

/-- Unfold a graph up to a user-supplied bound. Returns end this function.
    Calls require explicit expansion or a separate contract. No implicit skip. -/
def unfoldCFG (g : Graph) : Nat → Address → Plan
  | 0, pc => .blocked (.exhausted pc)
  | n+1, pc =>
    match g pc with
    | none => .blocked (.missing pc)
    | some i =>
      let fall := pc + BitVec.ofNat 32 i.packet.length
      match i.packet.action with
      | .ret _ => .line i .done
      | .branch _ d => .node i (fun b => unfoldCFG g n (if b then fall+d else fall))
      | .jump d => .line i (unfoldCFG g n (fall+d))
      | .call d => .blocked (.call pc (fall+d))
      | _ => .line i (unfoldCFG g n fall)

/-- No postcondition is accepted on a missing edge or a fault.
    The option quantifier includes the fast execution as well as every
    completion, so this rule is deliberately conservative on unknown Jcc. -/
def generate : Plan → (State → Prop) → State → Prop
  | .done, Q, s => Q s
  | .blocked _, _, _ => False
  | .node i k, Q, s =>
    i.present s ∧ ∀ c : Option Choices,
      let u := prepare s c
      ∃ t, Expr.eval u (lift i.packet) = .ok t ∧ generate (k (taken i.packet u)) Q t

/-- All paths retire finitely and reach Q. Faults have no introduction rule. -/
inductive Total (Q : State → Prop) : State → Prop where
  | stop {s} : Q s → Total Q s
  | step {s} (next : Option Choices → State)
      (ok : ∀ c, tick (prepare s c) = .ok (next c))
      (rest : ∀ c, Total Q (next c)) : Total Q s

theorem sound {p Q s} (h : generate p Q s) : Total Q s := by
  induction p generalizing s with
  | done => exact .stop h
  | blocked => exact False.elim h
  | node i k ih =>
    obtain ⟨hp,h⟩ := h
    let next := fun c => Classical.choose (h c)
    have spec := fun c => Classical.choose_spec (h c)
    refine .step next (fun c => ?_) (fun c => ih _ (spec c).2)
    have ht := (spec c).1
    exact tick_dispatch (s := prepare s c) (Site.fetch hp) ((lift_sound _ _).symm.trans ht)

theorem Total.run {Q s} (h : Total Q s) :
    ∃ n t, runFuel n s = .ok t ∧ Q t := by
  induction h with
  | stop h => exact ⟨0,_,rfl,h⟩
  | @step s next ok rest ih =>
    have ht := ok none
    obtain ⟨n,u,hu,post⟩ := ih none
    change tick s = _ at ht
    exact ⟨n+1,u,by rw [runFuel,ht]; exact hu,post⟩

theorem Total.bind {P Q s} (h : Total P s) (k : ∀ t, P t → Total Q t) :
    Total Q s := by
  induction h with
  | stop hp => exact k _ hp
  | step next ok _ ih => exact .step next ok ih

theorem compose (a b : Plan) (Q : State → Prop) (s : State) :
    generate (a.append b) Q s ↔ generate a (generate b Q) s := by
  induction a generalizing s with
  | done => rfl
  | blocked => rfl
  | node i k ih => simp only [Plan.append,generate,ih]

/-- A cutpoint rule. One finite proof per loop body, rather than one
    unrolling for every possible iteration count. -/
theorem loop {I Q : State → Prop} (rank : State → Nat) (body : Plan)
    (step : ∀ s, I s → generate body (fun t => Q t ∨ (I t ∧ rank t < rank s)) s)
    (s : State) (hs : I s) : Total Q s := by
  induction s using (measure rank).wf.induction with
  | h s ih =>
    apply (sound (step s hs)).bind
    rintro t (q | ⟨inv,lt⟩)
    · exact .stop q
    · exact ih t lt inv

/-- A local proof rule exposing dispatch only after checking the bytes. -/
theorem node {i k Q s} (present : Site.present i s)
    (branches : ∀ c : Option Choices, ∃ t, dispatch i.packet (prepare s c) = .ok t ∧
      generate (k (taken i.packet (prepare s c))) Q t) :
    generate (.node i k) Q s := by
  simp only [generate,lift_sound]
  exact ⟨present,branches⟩

macro "ax86_step" : tactic =>
  `(tactic| (apply Ax86.VC.node; · constructor <;> first | rfl | assumption
             intro choice))

#print axioms sound
#print axioms compose
#print axioms loop
end Ax86.VC
