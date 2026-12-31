import Ax86.Core.State
namespace Ax86
inductive Instruction where
  | movImm (dst : Reg32) (value : Word32)
  | movReg (dst src : Reg32)
  | nop
  deriving Repr
structure Decoded where
  instruction : Instruction
  length : Nat
  deriving Repr
end Ax86
