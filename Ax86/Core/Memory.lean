import Ax86.Core.State
namespace Ax86

def Memory.read32 (m : Memory) (a : Address) : Option Word32 := do
  let b0 ← m a
  let b1 ← m (a + 1)
  let b2 ← m (a + 2)
  let b3 ← m (a + 3)
  return BitVec.ofNat 32 (b0.toNat + 256*b1.toNat + 65536*b2.toNat + 16777216*b3.toNat)

def Memory.write32 (m : Memory) (a : Address) (v : Word32) : Option Memory :=
  if (m.read32 a).isSome then
    some (fun p =>
      if p = a then some (BitVec.ofNat 8 v.toNat)
      else if p = a + 1 then some (BitVec.ofNat 8 (v.toNat / 256))
      else if p = a + 2 then some (BitVec.ofNat 8 (v.toNat / 65536))
      else if p = a + 3 then some (BitVec.ofNat 8 (v.toNat / 16777216))
      else m p)
  else none

end Ax86
