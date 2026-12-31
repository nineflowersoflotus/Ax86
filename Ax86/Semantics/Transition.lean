import Ax86.Semantics.Execution
import Ax86.Semantics.Memory
namespace Ax86

inductive Operation where
  | register (d : Decoded)
  | memory (i : MemoryInstruction) (length : Nat)
  deriving Repr

def step (op : Operation) (s : State) : Except MemoryFault State :=
  match op with
  | .register d => .ok (execute d s)
  | .memory i n => do
    let t ← executeMemory i s
    return { t with eip := s.eip + BitVec.ofNat 32 n }

def runChecked : List Operation → State → Except MemoryFault State
  | [], s => .ok s
  | i :: rest, s => do
    let t ← step i s
    runChecked rest t

theorem register_step (d : Decoded) (s : State) :
    step (.register d) s = .ok (execute d s) := rfl

theorem register_run (ds : List Decoded) (s : State) :
    runChecked (ds.map Operation.register) s = .ok (run ds s) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d rest ih =>
    simp [runChecked, step, run, ih]

end Ax86
