import Ax86.ISA.Addressing
namespace Ax86
inductive MemoryInstruction where
  | cmpImm (src : EffectiveAddress) (value : Word32)
  | load (dst : Reg32) (src : EffectiveAddress)
  | store (dst : EffectiveAddress) (src : Reg32)
  | storeImm (dst : EffectiveAddress) (value : Word32)
  | push (src : Reg32)
  | pop (dst : Reg32)
  deriving Repr
end Ax86
