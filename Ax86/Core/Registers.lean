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

namespace Ax86
abbrev Word16 := BitVec 16

def Registers.write16 (r : Registers) (d : Reg32) (v : Word16) : Registers :=
  r.write d ((r.read d).extractLsb' 16 16 ++ v)

inductive Reg8 where
  | al | cl | dl | bl | ah | ch | dh | bh
  deriving Repr, DecidableEq

def Reg8.parent : Reg8 → Reg32
  | .al | .ah => .eax
  | .cl | .ch => .ecx
  | .dl | .dh => .edx
  | .bl | .bh => .ebx

def Reg8.offset : Reg8 → Nat
  | .al | .cl | .dl | .bl => 0
  | _ => 8

def Registers.read8 (r : Registers) (d : Reg8) : Word8 :=
  (r.read d.parent).extractLsb' d.offset 8

def Registers.write8 (r : Registers) (d : Reg8) (v : Word8) : Registers :=
  r.write d.parent (if d.offset = 0 then (r.read d.parent).extractLsb' 8 24 ++ v
    else (r.read d.parent).extractLsb' 16 16 ++ v ++ (r.read d.parent).truncate 8)

@[simp] theorem read8_write8 (r : Registers) (d : Reg8) (v : Word8) :
    (r.write8 d v).read8 d = v := by
  simp only [Registers.read8, Registers.write8, read_write_same]
  generalize r.read d.parent = x
  ext i hi
  have low (w : Nat) (y : BitVec w) :
      (y ++ v).getLsbD i = v[i] := by
    rw [BitVec.getLsbD_append, if_pos hi]
    rfl
  have high (y : Word16) (z : Word8) :
      (y ++ v ++ z).getLsbD (8+i) = v[i] := by
    rw [BitVec.getLsbD_append, if_neg (by omega), Nat.add_sub_cancel_left]
    exact low 16 _
  cases d <;> simp [Reg8.offset, hi, BitVec.getLsbD_extractLsb'] <;>
    first | exact low 24 _ | exact high _ _

theorem write16_spec (r : Registers) (d : Reg32) (v : Word16) :
    (r.write16 d v).read d = (r.read d).extractLsb' 16 16 ++ v := by
  simp only [Registers.write16, read_write_same]
end Ax86
