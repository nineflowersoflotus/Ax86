import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Ax86.Refinement.FloatingPoint.Normal

namespace Ax86.X87
noncomputable section

def unitAt (e : ℤ) : ℝ := (2:ℝ)^e
def realD (d : Dyadic) : ℝ := (signedMant d.neg d.mant : ℝ) * unitAt d.exp

theorem unit_add (a b : ℤ) : unitAt (a+b) = unitAt a * unitAt b :=
  zpow_add₀ (by norm_num) _ _

theorem unit_nat (n : ℕ) : unitAt n = (2:ℝ)^n := by simp [unitAt]

theorem align_real (d : Dyadic) (e : ℤ) (h : d.mant ≠ 0 → e ≤ d.exp) :
    (d.align e : ℝ) * unitAt e = realD d := by
  by_cases hz : d.mant = 0
  · simp [Dyadic.align,hz,realD,signedMant]
  have he : unitAt d.exp = (2:ℝ)^(d.exp-e).toNat * unitAt e := by
    rw [← unit_nat, ← unit_add, Int.toNat_of_nonneg (sub_nonneg.mpr (h hz)), sub_add_cancel]
  unfold realD
  rw [he]
  cases hs : d.neg <;> simp [Dyadic.align,hz,hs,signedMant] <;> ring

theorem real_mul (a b : Dyadic) : realD (a.mul b) = realD a * realD b := by
  cases ha : a.neg <;> cases hb : b.neg <;>
    simp [realD,Dyadic.mul,signedMant,ha,hb,unit_add] <;> ring

theorem real_add (a b : Dyadic) (rc : Rounding) :
    realD (a.add b rc) = realD a + realD b := by
  let e := commonExponent a b
  let z := a.align e + b.align e
  have ha : a.mant ≠ 0 → e ≤ a.exp := by
    intro h
    simp [e,commonExponent,h]
    split <;> simp
  have hb : b.mant ≠ 0 → e ≤ b.exp := by
    intro h
    simp [e,commonExponent,h]
    split <;> simp
  have hz : signedMant (a.add b rc).neg (a.add b rc).mant = z := by
    change signedMant (if z == 0 then _ else decide (z < 0)) z.natAbs = z
    unfold signedMant
    by_cases h : z = 0
    · simp [h]
    simp [h]
    split
    · rename_i hlt; rw [abs_of_neg hlt,neg_neg]
    · rename_i hge; rw [abs_of_nonneg (le_of_not_gt hge)]
  rw [← align_real a e ha, ← align_real b e hb]
  unfold realD
  rw [hz]
  change ((a.align e + b.align e : ℤ) : ℝ) * unitAt e = _
  rw [Int.cast_add,add_mul]

def budget (d : Dyadic) (p : ℕ) : ℝ := quantum d p * unitAt d.exp / 2

theorem nearest_real (d : Dyadic) (p : ℕ) :
    |(signedMant d.neg (roundedMantissa d p .nearestEven) : ℝ) * unitAt d.exp - realD d| ≤
      budget d p := by
  have h := roundedMantissa_nearest d p
  rw [← signed_error d.neg] at h
  have hi : 2 * |(signedMant d.neg (roundedMantissa d p .nearestEven) : ℝ) -
      (signedMant d.neg d.mant : ℝ)| ≤ (quantum d p : ℝ) := by
    have hh := Nat.cast_le (α := ℤ) |>.mpr h
    rw [Nat.cast_mul,Int.natCast_natAbs] at hh
    exact_mod_cast hh
  have hp : 0 < unitAt d.exp := by unfold unitAt; positivity
  unfold realD budget
  rw [← sub_mul, abs_mul, abs_of_pos hp]
  linarith [mul_le_mul_of_nonneg_right hi hp.le]

end
end Ax86.X87

namespace Ax86.X87
noncomputable section

theorem scale_sign (b : Bool) (m n : ℕ) :
    (signedMant b (m*n) : ℝ) = (signedMant b m : ℝ) * n := by
  cases b <;> simp [signedMant]

def compact (x : Dyadic) (q : Quantized) (p : ℕ) : Dyadic :=
  ⟨x.neg,q.significand,q.unbiased - (p-1 : ℕ)⟩

theorem expanded_real (x : Dyadic) (q : Quantized) (p : ℕ) (hp : 1 ≤ p) (hu : p ≤ 64) :
    realD (expanded x q p) = realD (compact x q p) := by
  simp only [realD,expanded,compact,scale_sign,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_assoc, ← unit_nat, ← unit_add]
  congr 2
  omega

theorem quantized_real (x : Dyadic) (p : ℕ) (hp : 1 ≤ p)
    (hn : x.mant ≠ 0) (hw : p ≤ leading x.mant x.mant+1) :
    |realD (compact x (quantize x p .nearestEven) p) - realD x| ≤ budget x p := by
  have ⟨hm,he⟩ := quantize_grid x p .nearestEven hn hp hw
  have h := nearest_real x p
  rw [← hm,scale_sign,scale_sign] at h
  let k := leading x.mant x.mant
  have hex : unitAt ((quantize x p .nearestEven).unbiased - (p-1 : ℕ)) =
      ((if rounded .nearestEven x.neg (x.mant / quantum x p) (x.mant % quantum x p)
          (quantum x p) == 2^p then 2 else 1 : ℕ) : ℝ) * quantum x p * unitAt x.exp := by
    rw [he]
    unfold quantum
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    split <;> norm_num <;> rw [← unit_nat]
    · rw [show (2:ℝ) = unitAt 1 by norm_num [unitAt], ← unit_add, ← unit_add]
      congr 1
      omega
    · rw [← unit_add]
      congr 1
      omega
  simp only [realD,compact] at h ⊢
  rw [hex]
  simpa only [mul_assoc] using h

end
end Ax86.X87
