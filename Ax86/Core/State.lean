import Ax86.X87.Stack
namespace Ax86
structure Flags where
  cf : Option Bool := none
  pf : Option Bool := none
  af : Option Bool := none
  zf : Option Bool := none
  sf : Option Bool := none
  ofl : Option Bool := none
abbrev Memory := Address → Option Word8
structure State where
  regs : Registers
  eip : Address
  flags : Flags
  memory : Memory
  fpu : X87.Stack := {}
def State.initial : State :=
  { regs := fun _ => 0, eip := 0, flags := {}, memory := fun _ => none }
def State.setReg (s : State) (r : Reg32) (v : Word32) : State :=
  { s with regs := s.regs.write r v }
end Ax86
