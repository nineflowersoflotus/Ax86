import Ax86.Refinement.FloatingPoint.Rounding
import Ax86.Verification.X87.Transfer

namespace Ax86.X87

/-- Normal range and scaled explicit integer bit. No execution hypotheses. -/
structure ExtendedRange (x : Dyadic) (q : Quantized) (p : Nat) : Prop where
  before : -16382 ≤ x.exp + leading x.mant x.mant
  lo : -16382 ≤ q.unbiased
  hi : q.unbiased ≤ 16383
  lower : 2^63 ≤ q.significand * 2^(64-p)
  upper : q.significand * 2^(64-p) < 2^64

def expanded (x : Dyadic) (q : Quantized) (p : Nat) : Dyadic :=
  ⟨x.neg, q.significand * 2^(64-p), q.unbiased-63⟩

theorem extended_normal {x q p} (h : ExtendedRange x q p) :
    ∃ v, asExtended x q p = .ok v ∧ finite v = .ok (expanded x q p) := by
  obtain ⟨before,lo,hi,lower,upper⟩ := h
  have pos : 0 < q.significand := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [show q.significand = 0 by omega, Nat.zero_mul] at lower
    omega
  have pack : ∃ v, asExtended x q p = .ok v := by
    unfold asExtended
    simp only [beq_eq_false_iff_ne.mpr (by omega : q.significand ≠ 0),
      Bool.false_eq_true, if_false, if_neg (by omega : ¬ x.exp + leading x.mant x.mant < -16382),
      if_neg (by omega : ¬ q.unbiased > 16383)]
    exact ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := pack
  obtain ⟨sg,e,m⟩ := asExtended_fields _ _ _ _ hv pos lo hi upper
  have bit : v.significand.msb = true := by
    rw [BitVec.msb_eq_decide]
    simp only [decide_eq_true_eq]
    omega
  have nz : v.exponent ≠ 0 := by
    intro he
    rw [he] at e
    simp at e
    omega
  have ne : v.exponent.toNat ≠ 32767 := by omega
  have nz' : v.exponent.toNat ≠ 0 := by omega
  have frac : 2^63 + v.significand.toNat % 2^63 = v.significand.toNat := by omega
  refine ⟨v,hv,?_⟩
  simp only [finite, Extended.value, beq_eq_false_iff_ne.mpr nz, Bool.false_and,
    Bool.false_eq_true, if_false, bit, Bool.not_true]
  unfold ieee
  simp only [show 2*16383+1 = (32767 : Nat) by decide, beq_eq_false_iff_ne.mpr ne,
    beq_eq_false_iff_ne.mpr nz', Bool.false_eq_true, if_false, frac, sg, m, e, expanded]
  congr 2 <;> omega

structure SingleRange (x : Dyadic) (q : Quantized) : Prop where
  before : -126 ≤ x.exp + leading x.mant x.mant
  lo : -126 ≤ q.unbiased
  hi : q.unbiased ≤ 127
  lower : 2^23 ≤ q.significand
  upper : q.significand < 2^24

theorem single_normal {x q} (h : SingleRange x q) :
    ∃ w, asSingle x q = .ok w ∧ binary32 w = .finite ⟨x.neg,q.significand,q.unbiased-23⟩ := by
  obtain ⟨before,lo,hi,lower,upper⟩ := h
  have pack : ∃ w, asSingle x q = .ok w := by
    unfold asSingle
    simp only [beq_eq_false_iff_ne.mpr (by omega : q.significand ≠ 0),
      Bool.false_eq_true, if_false, if_neg (by omega : ¬ x.exp + leading x.mant x.mant < -126),
      if_neg (by omega : ¬ q.unbiased > 127)]
    exact ⟨_,rfl⟩
  obtain ⟨w,hw⟩ := pack
  exact ⟨w,hw,asSingle_value _ _ _ hw lower upper lo hi⟩

#print axioms extended_normal
end Ax86.X87

namespace Ax86.X87
def loaded32 (w : Word32) := normal32 w.msb (w.extractLsb' 23 8) (w.extractLsb' 0 23)
def decoded32 (w : Word32) : Dyadic :=
  ⟨w.msb,(2^23 + (w.extractLsb' 0 23).toNat)*2^40,
    ((w.extractLsb' 23 8).toNat : Int)-127-63⟩

structure Normal32 (w : Word32) : Prop where
  lo : 0 < (w.extractLsb' 23 8).toNat
  hi : (w.extractLsb' 23 8).toNat < 255

theorem finite_normal (v : Extended) (hlo : 0 < v.exponent.toNat)
    (hhi : v.exponent.toNat < 32767) (b : v.significand.msb = true) :
    finite v = .ok ⟨v.sign,v.significand.toNat,(v.exponent.toNat : Int)-16383-63⟩ := by
  have en : v.exponent ≠ 0 := by intro h; rw [h] at hlo; simp at hlo
  have low := b
  rw [BitVec.msb_eq_decide,decide_eq_true_eq] at low
  have frac : 2^63 + v.significand.toNat % 2^63 = v.significand.toNat := by
    have := v.significand.isLt
    omega
  simp only [finite,Extended.value,beq_eq_false_iff_ne.mpr en,Bool.false_and,
    Bool.false_eq_true,if_false,b,Bool.not_true,ieee,
    show 2*16383+1 = (32767 : Nat) by decide,
    beq_eq_false_iff_ne.mpr (by omega : v.exponent.toNat ≠ 32767),
    beq_eq_false_iff_ne.mpr (by omega : v.exponent.toNat ≠ 0),frac]
  <;> rfl

theorem normal_load {w : Word32} (h : Normal32 w) :
    widen w = .ok (loaded32 w) ∧ finite (loaded32 w) = .ok (decoded32 w) := by
  let e := w.extractLsb' 23 8
  let f := w.extractLsb' 0 23
  have lo : 0 < e.toNat := h.lo
  have hi : e.toNat < 255 := h.hi
  have nz : e ≠ 0 := by intro h; rw [h] at lo; contradiction
  have nm : e ≠ 255 := by intro h; rw [h] at hi; exact (Nat.lt_irrefl 255) hi
  constructor
  · change (if e == 255 then _ else if e == 0 then _ else _) = _
    simp only [beq_eq_false_iff_ne.mpr nz,beq_eq_false_iff_ne.mpr nm,Bool.false_eq_true,if_false]
    rfl
  let v := loaded32 w
  obtain ⟨sg,ex,m,hlo,hhi⟩ := normal_exact w.msb e f lo hi
  change v.significand.toNat = _ at m
  change 0 < v.exponent.toNat at hlo
  change v.exponent.toNat < 32767 at hhi
  change (v.exponent.toNat : Int) - 16383 = _ at ex
  have b : v.significand.msb = true := by
    rw [BitVec.msb_eq_decide,decide_eq_true_eq]
    omega
  change finite v = _
  rw [finite_normal v hlo hhi b,m,ex]
  rfl
end Ax86.X87
