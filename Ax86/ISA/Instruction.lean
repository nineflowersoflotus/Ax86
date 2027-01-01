import Ax86.Core.State
namespace Ax86
inductive ALU where
  | add | sub | cmp | band | bor | bxor | test
  deriving Repr
inductive Source32 where
  | reg (r : Reg32)
  | imm (v : Word32)
  deriving Repr
inductive Unary32 where
  | inc | dec | neg | bnot
  deriving Repr
inductive Instruction where
  | movImm (dst : Reg32) (value : Word32)
  | movReg (dst src : Reg32)
  | addImm (dst : Reg32) (value : Word32)
  | subImm (dst : Reg32) (value : Word32)
  | cmpImm (dst : Reg32) (value : Word32)
  | alu (op : ALU) (dst : Reg32) (src : Source32)
  | unary (op : Unary32) (dst : Reg32)
  | movByte (dst : Reg8) (v : Word8)
  | testByteImm (dst : Reg8) (value : Word8)
  | xorByte (dst src : Reg8)
  | extendByte (signed : Bool) (dst : Reg32) (src : Reg8)
  | nop
  deriving Repr
structure Decoded where
  instruction : Instruction
  length : Nat
  deriving Repr
end Ax86
