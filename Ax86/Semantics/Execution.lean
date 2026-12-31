import Ax86.ISA.Instruction
namespace Ax86
def execute (d : Decoded) (s : State) : State :=
  let next := match d.instruction with
    | .movImm dst v => s.setReg dst v
    | .movReg dst src => s.setReg dst (s.regs.read src)
    | .nop => s
  { next with eip := s.eip + BitVec.ofNat 32 d.length }
def run : List Decoded → State → State
  | [], s => s
  | d :: ds, s => run ds (execute d s)
theorem run_append (a b : List Decoded) (s : State) :
    run (a ++ b) s = run b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons d ds ih => simp [run, ih]
end Ax86
