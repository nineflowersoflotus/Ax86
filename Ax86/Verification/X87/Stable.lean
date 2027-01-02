import Ax86.Verification.Certificate
namespace Ax86.X87
open VC

/-- An execution stable under changes to the six integer flags. -/
def Stable (n : Nat) (s t : State) : Prop :=
  ∀ (pick : Schedule) f, ∃ g, replay pick n {s with flags := f} = .ok {t with flags := g}

theorem replay_append (n m : Nat) (pick : Schedule) (s : State) :
    replay pick (n+m) s = (replay pick n s).bind (replay (fun j => pick (j+n)) m) := by
  induction n generalizing pick s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add,replay,replay]
    cases h : tick (prepare s (pick 0)) with
    | error => rfl
    | ok u => exact ih (fun j => pick (j+1)) u

theorem Stable.join {n m s t u} (a : Stable n s t) (b : Stable m t u) :
    Stable (n+m) s u := by
  intro pick f
  obtain ⟨g,hg⟩ := a pick f
  rw [replay_append,hg]
  exact b _ g

inductive Passive : Instr → Prop
  | load (a) : Passive (.load a)
  | mem (op a) : Passive (.mem op a)
  | dup (j) : Passive (.dup j)
  | div (j r p) : Passive (.divReg j r p)
  | const (b) : Passive (.constant b)
  | store (a p) : Passive (.store a p)

set_option maxHeartbeats 900000
theorem passive_ok {s t : State} {i} (hi : Passive i) (h : executeFP s i = .ok t) (f : Flags) :
    executeFP {s with flags := f} i = .ok {t with flags := f} ∧
    ((∀ a p, i ≠ .store a p) → t.memory = s.memory) := by
  have rs (a) : readSingle {s with flags := f} a = readSingle s a := rfl
  have ea (a : EffectiveAddress) : a.eval {s with flags := f} = a.eval s := rfl
  cases hi <;>
    simp only [executeFP,rs,ea,Bind.bind,Except.bind,Except.mapError,Pure.pure,Except.pure,
      MonadExceptOf.throw,Except.error.injEq] at h ⊢
  all_goals split at h <;> simp_all only [Bool.false_eq_true,if_false,if_true]
  all_goals repeat' first | contradiction | split at h
  all_goals simp_all only [reduceCtorEq,Except.ok.injEq]
  all_goals cases h <;> simp

theorem Stable.one {s t : State} {i n} (p : Passive i)
    (hf : fetch s.memory s.eip = .ok ⟨.fp i,n⟩) (ok : tick s = .ok t) :
    Stable 1 s t ∧ ((∀ a b, i ≠ .store a b) → t.memory = s.memory ∧
      t.eip = s.eip + BitVec.ofNat 32 n) := by
  unfold tick at ok
  rw [hf] at ok
  change dispatch ⟨.fp i,n⟩ s = .ok t at ok
  unfold dispatch at ok
  cases he : executeFP s i with
  | error e => cases e <;> simp [he] at ok
  | ok u =>
    simp only [he,Except.ok.injEq] at ok
    subst t
    refine ⟨?_,fun ns => ⟨(passive_ok p he s.flags).2 ns,rfl⟩⟩
    intro pick f
    let v := prepare {s with flags := f} (pick 0)
    have h1 : executeFP v i = .ok {u with flags := v.flags} := (passive_ok p he v.flags).1
    have r : tick v = .ok {{u with flags := v.flags} with eip := s.eip + BitVec.ofNat 32 n} := by
      apply tick_dispatch (s := v) (p := ⟨.fp i,n⟩) hf
      simp only [dispatch,h1]; rfl
    refine ⟨v.flags,?_⟩
    rw [replay,show tick (prepare {s with flags := f} (pick 0)) = _ from r]
    rfl
end Ax86.X87

namespace Ax86.X87
theorem Stable.prepend {s t : State} {i n k} (p : Passive i) (ns : ∀ a b, i ≠ .store a b)
    (hf : fetch s.memory s.eip = .ok ⟨.fp i,n⟩) (ok : runFuel (k+1) s = .ok t)
    (tail : ∀ u : State, u.memory = s.memory → u.eip = s.eip + BitVec.ofNat 32 n →
      runFuel k u = .ok t → Stable k u t) : Stable (k+1) s t := by
  rw [runFuel] at ok
  cases he : tick s with
  | error e => simp [he] at ok
  | ok u =>
    rw [he] at ok
    obtain ⟨h,eq⟩ := Stable.one p hf he
    rw [Nat.add_comm]
    exact h.join (tail u (eq ns).1 (eq ns).2 ok)

theorem Stable.two {s t : State} {i n a pop k}
    (hf : fetch s.memory s.eip = .ok ⟨.fp i,n⟩) (p : Passive i) (ns : ∀ a b, i ≠ .store a b)
    (store : fetch s.memory (s.eip + BitVec.ofNat 32 n) = .ok ⟨.fp (.store a pop),k⟩)
    (ok : runFuel 2 s = .ok t) : Stable 2 s t := by
  refine Stable.prepend p ns hf ok ?_
  intro u mem ip r
  rw [← mem,← ip] at store
  have tickOK : tick u = .ok t := by
    rw [runFuel] at r
    cases h : tick u <;> simp [h,runFuel] at r ⊢
    exact r
  exact (Stable.one (.store a pop) store tickOK).1

theorem Stable.three {s t : State} {src op a dst i n k}
    (load : fetch s.memory s.eip = .ok ⟨.fp (.load src),i⟩)
    (arith : fetch s.memory (s.eip+BitVec.ofNat 32 i) = .ok ⟨.fp (.mem op a),n⟩)
    (store : fetch s.memory (s.eip+BitVec.ofNat 32 i+BitVec.ofNat 32 n) =
      .ok ⟨.fp (.store dst true),k⟩)
    (ok : runFuel 3 s = .ok t) : Stable 3 s t := by
  refine Stable.prepend (.load src) (by simp) load ok ?_
  intro u mem ip r
  rw [← mem,← ip] at arith store
  exact Stable.two arith (.mem op a) (by simp) store r

#print axioms Stable.three
end Ax86.X87
