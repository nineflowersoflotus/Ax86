import Ax86.CaseStudies.Bully.Reciprocal
import Numerical
import Ax86.Verification.X87.Division
namespace Ax86.X87
noncomputable section
theorem quotient_error (a b : Dyadic) (p : ℕ) (hp : 0 < p) (hb : b.mant ≠ 0)
    (sa : a.neg = false) (sb : b.neg = false) :
    |realD (compact a (divideQ a b p .nearestEven) p) - realD a / realD b| ≤
      unitAt (a.exp-b.exp-quotientShift a b p)/2 := by
  let q := divideQ a b p .nearestEven
  let sh := quotientShift a b p
  let n := a.mant * 2^sh.toNat
  let d := b.mant * 2^(-sh).toNat
  let e := a.exp-b.exp-sh
  obtain ⟨c,hc,err⟩ := divideQ_grid a b p hp hb
  change q.unbiased = _ at hc
  let z := q.significand * 2^c
  change 2 * ((z : ℤ) * d - n).natAbs ≤ d at err
  have hh := Nat.cast_le (α := ℤ) |>.mpr err
  rw [Nat.cast_mul,Int.natCast_natAbs] at hh
  have hi : 2 * |(z : ℝ)*d-n| ≤ d := by exact_mod_cast hh
  have dp : (0:ℝ) < d := by unfold d; positivity
  have hn : |(z : ℝ)-(n:ℝ)/d| ≤ 1/2 := by
    rw [sub_div' (ne_of_gt dp),abs_div,abs_of_pos dp,div_le_iff₀ dp]
    linarith
  have eq1 : realD (compact a q p) = z * unitAt e := by
    have eq : q.unbiased - ((p-1 : ℕ) : ℤ) = (c : ℤ) + e := by
      unfold e sh quotientShift; omega
    simp only [realD,compact,sa,signedMant,Bool.false_eq_true,if_false,Int.cast_natCast,eq,
      unit_add,unit_nat,z,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  have eq2 : realD a / realD b = (n:ℝ)/d * unitAt e := by
    simp only [realD,sa,sb,signedMant,Bool.false_eq_true,if_false,Int.cast_natCast,n,d,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [mul_div_mul_comm,mul_div_mul_comm, mul_assoc,← unit_nat,← unit_nat]
    have shift : (sh.toNat : ℤ) - ((-sh).toNat : ℤ) + e = a.exp-b.exp := by unfold e; omega
    unfold unitAt
    rw [← zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),← zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),shift]
  rw [eq1,eq2,← sub_mul,abs_mul,abs_of_pos (show 0 < unitAt e by unfold unitAt; positivity)]
  change _ ≤ unitAt e / 2
  linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ unitAt e by unfold unitAt; positivity)]
#print axioms quotient_error
end
end Ax86.X87

namespace Ax86.CaseStudies.Bully.Velocity
open X87
theorem reciprocal_error {s : State} {u v : Extended} {b : Dyadic} {p : Nat}
    (ip : s.eip = 0x46a7f1) (code : BytesAt s.memory 0x46a7f1 [0xde,0xf1])
    (cfg : Config s.fpu p) (one : s.fpu.st 0 = some u) (mass : s.fpu.st 1 = some v)
    (hu : finite u = .ok numerator) (hv : finite v = .ok b)
    (pos : b.neg = false) (nz : b.mant ≠ 0)
    (bounds : ExtendedRange numerator (divideQ numerator b p .nearestEven) p)
    (lo : -16382 < (divideQ numerator b p .nearestEven).unbiased) :
    ∃ t z d, tick s = .ok t ∧ t.fpu.st 0 = some z ∧ finite z = .ok d ∧
      |realD d - 1 / realD b| ≤ unitAt (numerator.exp-b.exp-quotientShift numerator b p)/2 := by
  obtain ⟨t,z,ht,_,_,_,_,hs,hf⟩ := reciprocal_tick ip code cfg one mass hu hv pos nz bounds lo
  have pc := cfg.pc
  unfold precision at pc
  have hp : 1 ≤ p ∧ p ≤ 64 := by
    split at pc <;> simp_all only [Option.some.injEq,reduceCtorEq] <;> omega
  refine ⟨t,z,_,ht,hs,hf,?_⟩
  rw [expanded_real _ _ _ hp.1 hp.2]
  have e := quotient_error numerator b p hp.1 nz rfl pos
  rw [show realD numerator = 1 by norm_num [realD,numerator,signedMant,unitAt]] at e
  exact e
#print axioms reciprocal_error
end Ax86.CaseStudies.Bully.Velocity
