import Ax86.Binary.Decode
namespace Ax86
structure ModRM where
  mode : Nat
  reg : Nat
  rm : Nat
  deriving Repr

def decodeModRM (b : Word8) : ModRM :=
  ⟨b.toNat / 64, b.toNat / 8 % 8, b.toNat % 8⟩

def decodeRegisterMov (op b : Word8) : Option Instruction := do
  let m := decodeModRM b
  if m.mode != 3 then none else
    let r ← regFromCode m.reg
    let rm ← regFromCode m.rm
    if op.toNat = 137 then some (.movReg rm r)
    else if op.toNat = 139 then some (.movReg r rm)
    else none
end Ax86
