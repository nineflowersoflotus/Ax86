import Std
namespace Ax86
abbrev Word8 := BitVec 8
abbrev Word32 := BitVec 32
abbrev Address := Word32
inductive Reg32 where
  | eax | ecx | edx | ebx | esp | ebp | esi | edi
  deriving DecidableEq, Repr
abbrev Registers := Reg32 → Word32
def Registers.read (r : Registers) (reg : Reg32) : Word32 := r reg
def Registers.write (r : Registers) (reg : Reg32) (v : Word32) : Registers :=
  fun target => if target = reg then v else r target
@[simp] theorem read_write_same (r : Registers) (reg : Reg32) (v : Word32) :
    (r.write reg v).read reg = v := by
  simp [Registers.read, Registers.write]
theorem read_write_other (r : Registers) (a b : Reg32) (v : Word32)
    (h : b ≠ a) : (r.write a v).read b = r.read b := by
  simp [Registers.read, Registers.write, h]
end Ax86
