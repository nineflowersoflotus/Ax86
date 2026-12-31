import Ax86.Core.Memory
import Ax86.ISA.MemoryInstruction
namespace Ax86
inductive MemoryFault where
  | read (address : Address)
  | write (address : Address)
  deriving Repr

/-- Flat memory model; faults return no committed successor. -/
def executeMemory (i : MemoryInstruction) (s : State) : Except MemoryFault State :=
  match i with
  | .load dst src =>
    let a := src.eval s
    match s.memory.read32 a with
    | some v => .ok (s.setReg dst v)
    | none => .error (.read a)
  | .store dst src =>
    let a := dst.eval s
    match s.memory.write32 a (s.regs.read src) with
    | some m => .ok { s with memory := m }
    | none => .error (.write a)
  | .push src =>
    let a := s.regs.read .esp - 4
    match s.memory.write32 a (s.regs.read src) with
    | some m => .ok { s.setReg .esp a with memory := m }
    | none => .error (.write a)
  | .pop dst =>
    let a := s.regs.read .esp
    match s.memory.read32 a with
    | some v => .ok ((s.setReg .esp (a + 4)).setReg dst v)
    | none => .error (.read a)

theorem push_unmapped (s : State) (r : Reg32)
    (h : s.memory.write32 (s.regs.read .esp - 4) (s.regs.read r) = none) :
    executeMemory (.push r) s = .error (.write (s.regs.read .esp - 4)) := by
  simp only [executeMemory, h]

end Ax86
