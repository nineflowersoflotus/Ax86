import Ax86.Semantics.Arithmetic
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
  | .cmpImm src value =>
    let a := src.eval s
    match s.memory.read32 a with
    | some w => .ok {s with flags := subFlags w value}
    | none => .error (.read a)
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
  | .storeImm dst value =>
    let a := dst.eval s
    match s.memory.write32 a value with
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

namespace Ax86
theorem storeImm_frame {s t : State} {a : EffectiveAddress} {v : Word32}
    (h : executeMemory (.storeImm a v) s = .ok t) :
    t.regs = s.regs ∧ t.flags = s.flags ∧ t.fpu = s.fpu ∧
    t.memory.read32 (a.eval s) = some v ∧
    ∀ p, p ≠ a.eval s → p ≠ a.eval s+1 → p ≠ a.eval s+2 →
      p ≠ a.eval s+3 → t.memory p = s.memory p := by
  simp only [executeMemory] at h
  split at h
  · rename_i m hm
    cases h
    exact ⟨rfl,rfl,rfl,Memory.read32_write32 hm,
      fun _ h0 h1 h2 h3 => Memory.write32_frame hm h0 h1 h2 h3⟩
  · contradiction
end Ax86
