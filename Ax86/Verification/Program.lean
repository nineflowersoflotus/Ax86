import Ax86.Verification.Hoare
import Ax86.Semantics.Program
namespace Ax86

def SafeSteps (pre : Assertion) (n : Nat) (post : Assertion) : Prop :=
  ∀ s, pre s → ∃ t, runFuel n s = .ok t ∧ post t

theorem runFuel_add (m n : Nat) (s : State) :
    runFuel (m + n) s = (runFuel m s).bind (runFuel n) := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add, runFuel, runFuel]
    cases tick s with
    | error => rfl
    | ok t => exact ih t

theorem SafeSteps.seq {P Q R : Assertion} {m n : Nat}
    (a : SafeSteps P m Q) (b : SafeSteps Q n R) : SafeSteps P (m+n) R := by
  intro s hs
  obtain ⟨t, ht, hq⟩ := a s hs
  obtain ⟨u, hu, hr⟩ := b t hq
  refine ⟨u, ?_, hr⟩
  rw [runFuel_add, ht]
  exact hu

/-- Backward symbolic execution through one fetched packet. -/
def wpStep (Q : Assertion) (s : State) : Prop :=
  ∃ t, tick s = .ok t ∧ Q t

theorem wpStep_rule (Q : Assertion) : SafeSteps (wpStep Q) 1 Q := by
  rintro s ⟨t, ht, hq⟩
  exact ⟨t, by rw [runFuel, ht]; rfl, hq⟩

theorem branch_rule (Q : Assertion) (cc : BitVec 4) (d : Word32) (n : Nat)
    (s : State) (hf : fetch s.memory s.eip = .ok ⟨.branch cc d, n⟩)
    (defined : condition s.flags cc ≠ none)
    (yes : condition s.flags cc = some true →
      Q { s with eip := s.eip + BitVec.ofNat 32 n + d })
    (no : condition s.flags cc = some false →
      Q { s with eip := s.eip + BitVec.ofNat 32 n }) : wpStep Q s := by
  unfold wpStep tick
  rw [hf]
  cases h : condition s.flags cc with
  | none => contradiction
  | some v =>
    cases v
    · refine ⟨_, ?_, no h⟩
      change dispatch ⟨.branch cc d, n⟩ s = _
      simp only [dispatch, h, Bool.false_eq_true, if_false]
    · refine ⟨_, ?_, yes h⟩
      change dispatch ⟨.branch cc d, n⟩ s = _
      simp only [dispatch, h, if_true]

theorem invariant_steps (I : Assertion) (preserve : ∀ s, I s → wpStep I s)
    (n : Nat) : SafeSteps I n I := by
  induction n with
  | zero => exact fun s h => ⟨s, rfl, h⟩
  | succ n ih => exact ih.seq (fun s h => wpStep_rule I s (preserve s h))

theorem execute_frame (d : Decoded) (s : State) : (execute d s).memory = s.memory := by
  obtain ⟨i, n⟩ := d
  cases i with
  | alu op dst src => cases op <;> rfl
  | unary op dst => cases op <;> rfl
  | _ => rfl
end Ax86

namespace Ax86

/-- A loop exits at an instruction boundary. The natural variant bounds
    the number of remaining steps without requiring a fixed trip count. -/
theorem loop_exit (I done : Assertion) (rank : State → Nat)
    (body : ∀ s, I s → ¬ done s → wpStep (fun t => I t ∧ rank t < rank s) s)
    (s : State) (hs : I s) :
    ∃ n ≤ rank s, ∃ t, runFuel n s = .ok t ∧ I t ∧ done t := by
  by_cases h : done s
  · exact ⟨0, Nat.zero_le _, s, rfl, hs, h⟩
  obtain ⟨t, ht, hi, lt⟩ := body s hs h
  obtain ⟨n, hn, u, hu, post⟩ := loop_exit I done rank body t hi
  exact ⟨n + 1, by omega, u, by rw [runFuel, ht]; exact hu, post⟩
termination_by rank s

theorem call_return_address (s : State) (d : Word32) (t : State)
    (h : dispatch ⟨.call d, 5⟩ s = .ok t) :
    t.memory.read32 (t.regs.read .esp) = some (s.eip + 5) ∧
    t.eip = s.eip + 5 + d ∧ t.regs.read .esp = s.regs.read .esp - 4 := by
  simp only [dispatch] at h
  split at h
  · contradiction
  · rename_i m hm
    cases h
    simp only [State.setReg, read_write_same]
    exact ⟨Memory.read32_write32 hm, rfl, trivial⟩

end Ax86
