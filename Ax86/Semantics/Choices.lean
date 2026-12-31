import Ax86.Semantics.Program

namespace Ax86
/-- Choices are indexed by flag, never by individual reads. -/
structure Choices where
  cf : Bool
  pf : Bool
  af : Bool
  zf : Bool
  sf : Bool
  ofl : Bool
  deriving Repr

def Flags.complete (f : Flags) (c : Choices) : Flags :=
  ⟨some (f.cf.getD c.cf), some (f.pf.getD c.pf), some (f.af.getD c.af),
   some (f.zf.getD c.zf), some (f.sf.getD c.sf), some (f.ofl.getD c.ofl)⟩

theorem completion_stable (f : Flags) (a b : Choices) :
    (f.complete a).complete b = f.complete a := rfl

/-- Concretize unknowns before stepping. Untouched flags stay concrete in the
    successor. A new undefined result can be chosen at the next boundary. -/
def chooseTick (s : State) (c : Choices) : Except Fault State :=
  tick { s with flags := s.flags.complete c }

inductive MayRun : Nat → State → Except Fault State → Prop
  | zero (s) : MayRun 0 s (.ok s)
  | fault {n s e} (c) : chooseTick s c = .error e → MayRun (n+1) s (.error e)
  | step {n s t out} (c) : chooseTick s c = .ok t → MayRun n t out → MayRun (n+1) s out

/-- Demonic interpretation, including faulting choices. -/
def mustWP (n : Nat) (Q : State → Prop) (s : State) : Prop :=
  ∀ out, MayRun n s out → ∃ t, out = .ok t ∧ Q t

private theorem known_or (a b : Option Bool) (x y z : Bool)
    (h : flagOr a b = some z) : (a.getD x || b.getD y) = z := by
  cases a with
  | none => cases b with
    | none => contradiction
    | some v => cases v <;> simp_all [flagOr]
  | some u =>
    cases u <;> cases b with
    | none => simp_all [flagOr]
    | some v => cases v <;> simp_all [flagOr]

/-- A decision by the fast partial evaluator holds in every completion. -/
theorem condition_refines (f : Flags) (c : Choices) (cc : BitVec 4) (v : Bool)
    (h : condition f cc = some v) : condition (f.complete c) cc = some v := by
  let signed := fun (x y : Option Bool) => (do pure ((← x) != (← y)) : Option Bool)
  have simple (x : Option Bool) (y : Bool) (inv : Bool)
      (hx : x.bind (fun b => some (b != inv)) = some v) :
      some (x.getD y != inv) = some v := by
    cases x with
    | none => contradiction
    | some => exact hx
  have compound (a b : Option Bool) (x y inv : Bool)
      (hx : (flagOr a b).bind (fun p => some (p != inv)) = some v) :
      some ((a.getD x || b.getD y) != inv) = some v := by
    cases he : flagOr a b with
    | none => rw [he] at hx; contradiction
    | some z => rw [he] at hx; rw [known_or a b x y z he]; exact hx
  have concrete (x y : Bool) : flagOr (some x) (some y) = some (x || y) := by
    cases x <;> cases y <;> rfl
  let x := f.sf.getD c.sf != f.ofl.getD c.ofl
  have signed_ok : (signed f.sf f.ofl).getD x = x := by
    unfold x signed
    cases f.sf <;> cases f.ofl <;> rfl
  have last (inv : Bool)
      (hx : (flagOr f.zf (signed f.sf f.ofl)).bind (fun p => some (p != inv)) = some v) :
      (flagOr (some (f.zf.getD c.zf)) (some x)).bind (fun p => some (p != inv)) = some v := by
    rw [concrete]
    have g := compound _ _ c.zf x inv hx
    rw [signed_ok] at g
    exact g
  unfold condition at *
  simp only [Flags.complete, concrete]
  split at h <;> rename_i e <;> simp only [e] at * <;>
    first | exact last _ h | exact simple _ _ _ h | exact compound _ _ _ _ _ h |
      (cases hs : f.sf <;> cases ho : f.ofl <;> simp only [hs, ho] at * <;>
        first | contradiction | exact h | exact compound _ _ _ _ _ h)
end Ax86

namespace Ax86
theorem mayRun_total (n : Nat) (s : State) : ∃ out, MayRun n s out := by
  let c : Choices := ⟨false,false,false,false,false,false⟩
  induction n generalizing s with
  | zero => exact ⟨_, .zero s⟩
  | succ n ih =>
    cases he : chooseTick s c with
    | error e => exact ⟨_, .fault c he⟩
    | ok t =>
      obtain ⟨out, rest⟩ := ih t
      exact ⟨out, .step c he rest⟩

theorem mustWP_step (n : Nat) (Q : State → Prop) (s : State) :
    mustWP (n+1) Q s ↔ ∀ c, ∃ t, chooseTick s c = .ok t ∧ mustWP n Q t := by
  constructor
  · intro h c
    cases he : chooseTick s c with
    | error e =>
      obtain ⟨_, impossible, _⟩ := h _ (.fault c he)
      contradiction
    | ok t => exact ⟨t, rfl, fun _ rest => h _ (.step c he rest)⟩
  · intro h out run
    cases run with
    | fault c he =>
      obtain ⟨_, ok, _⟩ := h c
      rw [ok] at he
      contradiction
    | step c he rest =>
      obtain ⟨_, ok, protect⟩ := h c
      rw [ok] at he
      cases he
      exact protect out rest

theorem mustWP_zero (Q : State → Prop) (s : State) : mustWP 0 Q s ↔ Q s := by
  constructor
  · intro h
    obtain ⟨_, he, post⟩ := h _ (.zero s)
    cases he
    exact post
  · intro post _ run
    cases run
    exact ⟨_,rfl,post⟩

theorem mustWP_seq (m n : Nat) (Q : State → Prop) (s : State) :
    mustWP (m + n) Q s ↔ mustWP m (mustWP n Q) s := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add, mustWP_zero]
  | succ m ih => simp only [Nat.succ_add, mustWP_step, ih]
end Ax86
