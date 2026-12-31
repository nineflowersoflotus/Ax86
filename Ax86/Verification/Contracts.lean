import Ax86.Semantics.Trace
import Ax86.Semantics.Choices
import Ax86.Verification.Program

namespace Ax86
theorem SafeSteps.consequence {P P' Q Q' : Assertion} {n : Nat}
    (h : SafeSteps P n Q) (pre : ∀ s, P' s → P s) (post : ∀ s, Q s → Q' s) :
    SafeSteps P' n Q' := by
  intro s hs
  obtain ⟨t, ht, hq⟩ := h s (pre s hs)
  exact ⟨t, ht, post t hq⟩

theorem SafeSteps.frame {P Q : Assertion} {n : Nat} (h : SafeSteps P n Q)
    (R : Assertion) (stable : ∀ s t, R s → tick s = .ok t → R t) :
    SafeSteps (fun s => P s ∧ R s) n (fun t => Q t ∧ R t) := by
  have keep {s t xs} (path : Path s xs t) (hr : R s) : R t := by
    induction path with
    | refl => exact hr
    | step he _ ih => exact ih (stable _ _ hr he)
  rintro s ⟨hp, hr⟩
  obtain ⟨t, ht, hq⟩ := h s hp
  obtain ⟨xs, _, path⟩ := bounded_path ht
  exact ⟨t, ht, hq, keep path hr⟩

def wpN (n : Nat) (Q : Assertion) (s : State) : Prop :=
  ∃ t, runFuel n s = .ok t ∧ Q t

theorem wpN_iff {P Q : Assertion} {n : Nat} :
    SafeSteps P n Q ↔ ∀ s, P s → wpN n Q s := Iff.rfl

theorem wpN_succ (n : Nat) (Q : Assertion) (s : State) :
    wpN (n+1) Q s ↔ wpStep (wpN n Q) s := by
  unfold wpStep wpN
  rw [runFuel]
  cases tick s <;> simp

theorem wpN_sound (n : Nat) (Q : Assertion) : SafeSteps (wpN n Q) n Q :=
  fun _ h => h

/-- A pre/post relation on entry and the first visit to the return PC. -/
def FunctionContract (entry ret : Address) (budget : Nat)
    (pre : Assertion) (post : State → State → Prop) : Prop :=
  ∀ s, s.eip = entry → pre s →
    let t := runTo ret budget s
    t.reason = .stopped ∧ post s t.finalState

/-- IA-32 cdecl integer callee-save obligations, excluding caller argument cleanup.
    Floating-point, direction flag, alignment and caller-owned memory are separate. -/
def cdeclGPR (s t : State) : Prop :=
  t.regs.read .esp = s.regs.read .esp + 4 ∧
  ∀ r ∈ [Reg32.ebx, .ebp, .esi, .edi], t.regs.read r = s.regs.read r

theorem ret_frame (s : State) (pc : Address)
    (h : s.memory.read32 (s.regs.read .esp) = some pc) :
    ∃ t, dispatch ⟨.ret 0, 1⟩ s = .ok t ∧ t.eip = pc ∧
      cdeclGPR s t ∧ t.memory = s.memory ∧ t.flags = s.flags := by
  simp only [dispatch, h]
  refine ⟨_, rfl, rfl, ⟨?_, ?_⟩, rfl, rfl⟩
  · simp [State.setReg]
  · intro r hr
    cases r <;> simp [State.setReg, Registers.read, Registers.write] at *

theorem jump_short_target (s : State) (b : Word8) :
    dispatch ⟨.jump (b.signExtend 32), 2⟩ s =
      .ok { s with eip := BitVec.ofInt 32 (s.eip.toInt + 2 + signedByte b) } := by
  rw [BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_toInt, disp8_bits]
  rfl

/-- Unroll a fixed, concrete number of successful-step obligations. -/
macro "ax86_wp" : tactic =>
  `(tactic| simp only [wpN_succ, wpStep, wpN, runFuel])
end Ax86
