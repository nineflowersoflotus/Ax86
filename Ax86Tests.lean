import Ax86
open Ax86
example : littleEndian32 0x78 0x56 0x34 0x12 = 0x12345678 := by decide
example : (match decodeOne [0xB8, 10, 0, 0, 0] with
  | .ok (d, []) => (execute d State.initial).regs.read .eax
  | _ => 0) = 10 := by decide
example : (match decodeOne [0xB8, 10] with
  | .error .truncated => true
  | _ => false) = true := by decide
example : (match decodeOne [0xCC] with
  | .error (.unsupported _) => true
  | _ => false) = true := by decide
