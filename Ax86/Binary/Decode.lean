import Ax86.ISA.Instruction
namespace Ax86
def regFromCode : Nat → Option Reg32
  | 0 => some .eax | 1 => some .ecx | 2 => some .edx | 3 => some .ebx
  | 4 => some .esp | 5 => some .ebp | 6 => some .esi | 7 => some .edi
  | _ => none
def littleEndian32 (a b c d : Word8) : Word32 :=
  BitVec.ofNat 32 (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat)
inductive DecodeError where
  | truncated
  | unsupported (opcode : Word8)
  deriving Repr
def decodeOne (bytes : List Word8) : Except DecodeError (Decoded × List Word8) :=
  match bytes with
  | [] => .error .truncated
  | op :: rest =>
    if op.toNat = 144 then
      .ok (⟨.nop, 1⟩, rest)
    else if op.toNat = 5 ∨ op.toNat = 45 ∨ op.toNat = 61 then
      match rest with
      | a :: b :: c :: d :: tail =>
        let v := littleEndian32 a b c d
        let i := if op.toNat = 5 then Instruction.addImm .eax v
          else if op.toNat = 45 then Instruction.subImm .eax v
          else Instruction.cmpImm .eax v
        .ok (⟨i, 5⟩, tail)
      | _ => .error .truncated
    else if 184 ≤ op.toNat ∧ op.toNat ≤ 191 then
      match rest with
      | a :: b :: c :: d :: tail =>
        match regFromCode (op.toNat - 184) with
        | some r => .ok (⟨.movImm r (littleEndian32 a b c d), 5⟩, tail)
        | none => .error (.unsupported op)
      | _ => .error .truncated
    else .error (.unsupported op)
end Ax86
