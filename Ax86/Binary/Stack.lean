import Ax86.Binary.Decode
import Ax86.Semantics.Transition
namespace Ax86

/-- Unified decoding for the existing subset and register PUSH/POP. -/
def decodeOperation (bytes : List Word8) : Except DecodeError (Operation × List Word8) :=
  match bytes with
  | [] => .error .truncated
  | op :: rest =>
    if 80 ≤ op.toNat ∧ op.toNat ≤ 95 then
      match regFromCode (op.toNat % 8) with
      | none => .error (.unsupported op)
      | some r =>
        let i := if op.toNat < 88 then MemoryInstruction.push r else MemoryInstruction.pop r
        .ok (.memory i 1, rest)
    else do
      let (d, tail) ← decodeOne bytes
      return (.register d, tail)

end Ax86
