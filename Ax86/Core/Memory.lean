import Ax86.Core.State
namespace Ax86

def Memory.read32 (m : Memory) (a : Address) : Option Word32 := do
  let b0 ← m a
  let b1 ← m (a + 1)
  let b2 ← m (a + 2)
  let b3 ← m (a + 3)
  return BitVec.ofNat 32 (b0.toNat + 256*b1.toNat + 65536*b2.toNat + 16777216*b3.toNat)

def Memory.write32 (m : Memory) (a : Address) (v : Word32) : Option Memory :=
  if (m.read32 a).isSome then
    some (fun p =>
      if p = a then some (BitVec.ofNat 8 v.toNat)
      else if p = a + 1 then some (BitVec.ofNat 8 (v.toNat / 256))
      else if p = a + 2 then some (BitVec.ofNat 8 (v.toNat / 65536))
      else if p = a + 3 then some (BitVec.ofNat 8 (v.toNat / 16777216))
      else m p)
  else none

end Ax86

namespace Ax86.Memory

theorem write32_frame {m m' : Memory} {a p : Address} {v : Word32}
    (h : m.write32 a v = some m') (h0 : p ≠ a) (h1 : p ≠ a + 1)
    (h2 : p ≠ a + 2) (h3 : p ≠ a + 3) : m' p = m p := by
  unfold write32 at h
  split at h
  · cases h
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3]
  · contradiction

theorem read32_write32 {m m' : Memory} {a : Address} {v : Word32}
    (h : m.write32 a v = some m') : m'.read32 a = some v := by
  unfold write32 at h
  split at h
  · cases h
    have h1 : a + 1 ≠ a := by bv_decide
    have h2 : a + 2 ≠ a := by bv_decide
    have h3 : a + 3 ≠ a := by bv_decide
    have h21 : a + 2 ≠ a + 1 := by bv_decide
    have h31 : a + 3 ≠ a + 1 := by bv_decide
    have h32 : a + 3 ≠ a + 2 := by bv_decide
    simp only [read32, if_true, if_neg h1, if_neg h2, if_neg h3,
      if_neg h21, if_neg h31, if_neg h32, Option.bind_eq_bind, Option.some_bind,
      pure, Option.pure_def, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have := v.isLt
    omega
  · contradiction
end Ax86.Memory

namespace Ax86.Memory
/-- An eight-byte read, with the same modular addressing as read32. -/
def read64 (m : Memory) (a : Address) : Option (BitVec 64) := do
  let lo ← m.read32 a
  let hi ← m.read32 (a+4)
  return hi ++ lo

theorem read64_words {m : Memory} {a : Address} {lo hi : Word32}
    (hl : m.read32 a = some lo) (hh : m.read32 (a+4) = some hi) :
    m.read64 a = some (hi ++ lo) := by
  unfold read64
  rw [hl]
  rw [hh]
  rfl
end Ax86.Memory
