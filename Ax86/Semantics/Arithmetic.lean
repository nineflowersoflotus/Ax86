import Ax86.Core.State
namespace Ax86

def sign32 (x : Word32) : Bool := decide (2147483648 ≤ x.toNat)

def parity8 (x : Word32) : Bool :=
  (List.range 8 |>.foldl (fun p i => p != (x.toNat / 2^i % 2 == 1)) false) == false

def addFlags (a b : Word32) : Flags :=
  let z := a + b
  { cf := some (decide (4294967296 ≤ a.toNat + b.toNat))
    pf := some (parity8 z)
    af := some (decide (16 ≤ a.toNat % 16 + b.toNat % 16))
    zf := some (z == 0)
    sf := some (sign32 z)
    ofl := some ((sign32 a == sign32 b) && (sign32 a != sign32 z)) }

def subFlags (a b : Word32) : Flags :=
  let z := a - b
  { cf := some (decide (a.toNat < b.toNat))
    pf := some (parity8 z)
    af := some (decide (a.toNat % 16 < b.toNat % 16))
    zf := some (z == 0)
    sf := some (sign32 z)
    ofl := some ((sign32 a != sign32 b) && (sign32 a != sign32 z)) }

end Ax86
