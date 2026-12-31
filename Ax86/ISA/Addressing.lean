import Ax86.Core.State
namespace Ax86
structure EffectiveAddress where
  base : Option Reg32 := none
  index : Option Reg32 := none
  scale : BitVec 2 := 0
  displacement : Word32 := 0
  deriving Repr

def EffectiveAddress.eval (a : EffectiveAddress) (s : State) : Address :=
  (a.base.map s.regs.read).getD 0 +
  (a.index.map s.regs.read).getD 0 * BitVec.ofNat 32 (2 ^ a.scale.toNat) +
  a.displacement
end Ax86
