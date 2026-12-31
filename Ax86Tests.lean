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

example : (addFlags 0xffffffff 1).cf = some true := by decide
example : (addFlags 0xffffffff 1).zf = some true := by decide
example : (addFlags 0x7fffffff 1).ofl = some true := by decide
example : (subFlags 0 1).cf = some true := by decide
example : (subFlags 0x80000000 1).ofl = some true := by decide
example : (addFlags 15 1).af = some true := by decide
example : parity8 3 = true := by decide
example : parity8 1 = false := by decide
example : (run [⟨.movImm .eax 10, 5⟩, ⟨.addImm .eax 20, 5⟩]
  State.initial).regs.read .eax = 30 := by decide
example : (match decodeOne [5, 20, 0, 0, 0] with
  | .ok (d, []) => (execute d State.initial).regs.read .eax
  | _ => 0) = 20 := by decide

example : (decodeModRM 0xc1).mode = 3 := by decide
example : (decodeModRM 0xc1).rm = 1 := by decide
example : (match decodeRegisterMov 0x89 0xc1 with
  | some (.movReg .ecx .eax) => true
  | _ => false) = true := by decide
example : (Memory.read32 (fun _ => some 0x12) 0) = some 0x12121212 := by decide
example : (match executeMemory (.push .eax) State.initial with
  | .error (.write _) => true
  | _ => false) = true := by decide
example : (match executeMemory (.pop .esp) { State.initial with memory := fun _ => some 1 } with
  | .ok s => s.regs.read .esp
  | _ => 0) = 0x01010101 := by decide

example : (match decodeOperation [0x50] with
  | .ok (.memory (.push .eax) 1, []) => true
  | _ => false) = true := by decide

example : (match runChecked [.memory (.push .eax) 1, .memory (.pop .ecx) 1]
    { State.initial with regs := fun r => if r = .esp then 0x1000 else 42,
      memory := fun _ => some 0 } with
  | .ok s => s.regs.read .ecx == 42 && s.regs.read .esp == 0x1000 && s.eip == 2
  | _ => false) = true := by decide

example : (match runChecked [.memory (.push .eax) 1] State.initial with
  | .error (.write _) => true
  | _ => false) = true := by decide
