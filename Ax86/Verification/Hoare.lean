import Ax86.Semantics.Execution
namespace Ax86
abbrev Assertion := State → Prop
def Hoare (pre : Assertion) (code : List Decoded) (post : Assertion) : Prop :=
  ∀ s, pre s → post (run code s)
theorem hoare_seq (p q r : Assertion) (a b : List Decoded)
    (ha : Hoare p a q) (hb : Hoare q b r) : Hoare p (a ++ b) r := by
  intro s hs
  rw [run_append]
  exact hb _ (ha s hs)
theorem mov_imm (r : Reg32) (v : Word32) :
    Hoare (fun _ => True) [⟨.movImm r v, 5⟩]
      (fun s => s.regs.read r = v) := by
  intro s _
  simp [run, execute, evalALU, State.setReg]
theorem add_imm (r : Reg32) (a b : Word32) :
    Hoare (fun s => s.regs.read r = a) [⟨.addImm r b, 5⟩]
      (fun s => s.regs.read r = a + b ∧ s.flags = addFlags a b) := by
  intro s hs
  simp [run, execute, evalALU, State.setReg, hs]

theorem sub_imm (r : Reg32) (a b : Word32) :
    Hoare (fun s => s.regs.read r = a) [⟨.subImm r b, 5⟩]
      (fun s => s.regs.read r = a - b ∧ s.flags = subFlags a b) := by
  intro s hs
  simp [run, execute, evalALU, State.setReg, hs]

theorem cmp_preserves_registers (s : State) (r : Reg32) (b : Word32) :
    (execute ⟨.cmpImm r b, 5⟩ s).regs = s.regs := by
  rfl

end Ax86
