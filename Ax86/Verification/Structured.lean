import Ax86.Verification.Certificate

namespace Ax86.VC

/-- Unfold one iteration or an acyclic function. Cut only on a return
    edge to the selected header. A callee gets its own return boundary.
    Fuel bounds graph expansion depth, not the number of loop iterations. -/
def expand (g : Graph) (cut : Option Address) : Nat → Address → Plan
  | 0, pc => .blocked (.exhausted pc)
  | n+1, pc =>
    match g pc with
    | none => .blocked (.missing pc)
    | some i =>
      let fall := pc + BitVec.ofNat 32 i.packet.length
      let next := fun dst => if cut == some dst then Plan.done else expand g cut n dst
      match i.packet.action with
      | .ret _ => .line i .done
      | .branch _ d => .node i (fun b => next (if b then fall+d else fall))
      | .jump d => .line i (next (fall+d))
      | .call d => .line i ((expand g none n (fall+d)).append (next fall))
      | _ => .line i (next fall)

/-- The supplied certificate proves the initialization and preservation
    VCs. A cut is never by itself evidence of a successful return. -/
structure LoopProof (body : Plan) (Q : State → Prop) (s : State) where
  inv : State → Prop
  rank : State → Nat
  init : inv s
  step : ∀ t, inv t → generate body (fun u => Q u ∨ (inv u ∧ rank u < rank t)) t

theorem LoopProof.total {p Q s} (cert : LoopProof p Q s) : Total Q s :=
  loop cert.rank p cert.step s cert.init

/-- Compose a proved subroutine with a continuation. The postcondition
    must be strong enough to justify the next fetch at the caller. -/
theorem chain {a b : Plan} {s : State} {P Q : State → Prop}
    (h : generate a P s) (k : ∀ t, P t → generate b Q t) :
    generate (a.append b) Q s := by
  rw [compose]
  induction a generalizing s with
  | done => exact k s h
  | blocked => exact False.elim h
  | node i edges ih =>
    refine ⟨h.1, fun c => ?_⟩
    obtain ⟨t,ok,tail⟩ := h.2 c
    exact ⟨t,ok,ih _ tail⟩

macro "ax86_loop " init:term " using " step:term : tactic =>
  `(tactic| exact Ax86.VC.LoopProof.total { init := $init, step := $step, inv := _, rank := _ })

macro "ax86_contract " proof:term : tactic =>
  `(tactic| refine Ax86.VC.chain $proof ?_)

#print axioms chain
#print axioms LoopProof.total
end Ax86.VC

namespace Ax86.VC
/-- Adapt single-step execution lemmas directly, without re-proving dispatch. -/
theorem retire {i : Site} {s Q rest} (atPC : i.present s)
    (step : ∀ c, ∃ t, tick (prepare s c) = .ok t ∧ generate rest Q t) :
    generate (.line i rest) Q s := by
  apply node atPC
  intro c
  obtain ⟨t,ok,k⟩ := step c
  have hf : fetch (prepare s c).memory (prepare s c).eip = .ok i.packet := Site.fetch atPC
  unfold tick at ok
  rw [hf] at ok
  exact ⟨t,ok,k⟩
end Ax86.VC
