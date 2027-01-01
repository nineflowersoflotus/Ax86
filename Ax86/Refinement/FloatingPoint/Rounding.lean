import Ax86.Refinement.FloatingPoint.Grid

namespace Ax86.X87

/-- Before exponent packing, round on the input dyadic's integer grid.
    The quantum is 2^(max(0,k+1-p)) times the input unit. -/
def quantum (x : Dyadic) (p : Nat) : Nat :=
  2^(leading x.mant x.mant+1-p)

def roundedMantissa (x : Dyadic) (p : Nat) (rc : Rounding) : Nat :=
  let d := quantum x p
  rounded rc x.neg (x.mant/d) (x.mant%d) d * d

theorem quantum_pos (x : Dyadic) (p : Nat) : 0 < quantum x p := by
  unfold quantum
  exact Nat.pow_pos (by decide)

theorem roundedMantissa_nearest (x : Dyadic) (p : Nat) :
    2 * ((roundedMantissa x p .nearestEven : Int) - x.mant).natAbs ≤ quantum x p := by
  simpa only [roundedMantissa, Int.natCast_mul] using nearest_grid x.mant (quantum x p)
    (quantum_pos x p) x.neg

theorem roundedMantissa_directed (x : Dyadic) (p : Nat) (rc : Rounding) :
    ((roundedMantissa x p rc : Int) - x.mant).natAbs < quantum x p := by
  let d := quantum x p
  have h := directed_bound rc x.neg (x.mant/d) (x.mant%d) d
    (Nat.mod_lt _ (quantum_pos x p))
  have e : ((x.mant/d : Nat) : Int) * d + (x.mant%d : Nat) = (x.mant : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_add, Nat.mul_comm, Nat.div_add_mod]
  rw [e] at h
  simpa only [roundedMantissa, Int.natCast_mul] using h

/-- The hardware's prepack quantizer, including a possible carry renormalization,
    has the same value as rounding the exact mantissa on its input grid. The
    hypothesis says no left-padding is needed; multiplication and stores of
    already-normalized wide values commonly satisfy it. -/
theorem quantize_grid (x : Dyadic) (p : Nat) (rc : Rounding)
    (hn : x.mant ≠ 0) (hp : 0 < p)
    (hw : p ≤ leading x.mant x.mant + 1) :
    let q := quantize x p rc
    let d := quantum x p
    let z := rounded rc x.neg (x.mant/d) (x.mant%d) d
    q.significand * (if z == 2^p then 2 else 1) * d =
      roundedMantissa x p rc ∧
    q.unbiased = x.exp + leading x.mant x.mant + (if z == 2^p then 1 else 0) := by
  have hsub : p - (leading x.mant x.mant+1) = 0 := by omega
  simp only [quantize, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, if_false,
    hsub, Nat.pow_zero, Nat.mul_one, quantum, roundedMantissa]
  constructor
  · split
    · rename_i he
      try simp only [he, if_true]
      have hz := eq_of_beq he
      rw [hz]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      rw [Nat.pow_succ]
      simp
    · rename_i he
      simp [he]
  · trivial

/-- A more precise statement linking quantize's exponent and significand to
    the prepack nearest-even error bound; no carry case is excluded. -/
theorem quantize_nearest_bound (x : Dyadic) (p : Nat)
    (hn : x.mant ≠ 0) (hp : 0 < p)
    (hw : p ≤ leading x.mant x.mant+1) :
    let q := quantize x p .nearestEven
    let d := quantum x p
    let z := rounded .nearestEven x.neg (x.mant/d) (x.mant%d) d
    2 * (((q.significand * (if z == 2^p then 2 else 1) * d : Nat) : Int) -
      x.mant).natAbs ≤ d := by
  dsimp only
  rw [(quantize_grid x p .nearestEven hn hp hw).1]
  exact roundedMantissa_nearest x p

/-- Addition/cancellation errors can be combined on a common exact grid
    without assuming independent rounding errors. -/
theorem add_error (a b ar br : Int) (ea eb : Nat)
    (ha : (ar-a).natAbs ≤ ea) (hb : (br-b).natAbs ≤ eb) :
    ((ar+br)-(a+b)).natAbs ≤ ea+eb := by omega

theorem abs_error (a b : Int) : ((a.natAbs : Int) - b.natAbs).natAbs ≤ (a-b).natAbs := by
  omega

#print axioms quantize_nearest_bound
#print axioms add_error
end Ax86.X87

namespace Ax86.X87

def signedMant (neg : Bool) (m : Nat) : Int :=
  if neg then -(m : Int) else m

theorem signed_error (neg : Bool) (a b : Nat) :
    (signedMant neg a - signedMant neg b).natAbs = ((a : Int) - b).natAbs := by
  cases neg <;> simp [signedMant] <;> omega

/-- An exact grid for the packed result, with an error bound in the original
    input dyadic's unit. Includes carry renormalization. The normal range and
    significand guards are explicitly stated; no subnormal behavior is claimed. -/
theorem single_nearest_refinement (x : Dyadic) (w : Word32)
    (hn : x.mant ≠ 0) (hw : 24 ≤ leading x.mant x.mant+1)
    (hs : 2^23 ≤ (quantize x 24 .nearestEven).significand)
    (ht : (quantize x 24 .nearestEven).significand < 2^24)
    (he : -126 ≤ (quantize x 24 .nearestEven).unbiased)
    (hh : (quantize x 24 .nearestEven).unbiased ≤ 127)
    (hp : asSingle x (quantize x 24 .nearestEven) = .ok w) :
    ∃ n : Int, gridValue (binary32 w) x.exp n ∧
      2 * (n - signedMant x.neg x.mant).natAbs ≤ quantum x 24 := by
  let q := quantize x 24 .nearestEven
  let k := leading x.mant x.mant
  let d := quantum x 24
  let z := rounded .nearestEven x.neg (x.mant/d) (x.mant%d) d
  have ⟨hm,hExp⟩ := quantize_grid x 24 .nearestEven hn (by decide) hw
  change q.significand * (if z == 2^24 then 2 else 1) * d = _ at hm
  change q.unbiased = x.exp + k + (if z == 2^24 then 1 else 0) at hExp
  have hshift : x.exp ≤ q.unbiased-23 := by
    rw [hExp]
    split <;> omega
  have hd : 2^(q.unbiased-23-x.exp).toNat = (if z == 2^24 then 2 else 1) * d := by
    rw [hExp]
    by_cases hz : z = 2^24
    · simp only [hz, beq_self_eq_true, if_true]
      have exp : (x.exp + (k : Int) + 1 - 23 - x.exp).toNat = (k+1-24)+1 := by omega
      rw [exp, Nat.pow_succ]
      change 2^(k+1-24)*2 = 2*2^(k+1-24)
      exact Nat.mul_comm _ _
    · simp only [beq_eq_false_iff_ne.mpr hz, Bool.false_eq_true, if_false]
      have exp : (x.exp + (k : Int) + 0 - 23 - x.exp).toNat = k+1-24 := by omega
      rw [exp]
      simp [d, quantum, k]
  have hq : q.significand ≠ 0 := by
    change 2^23 ≤ q.significand at hs
    omega
  refine ⟨signedMant x.neg (roundedMantissa x 24 .nearestEven), ?_, ?_⟩
  · rw [asSingle_value x q w hp hs ht he hh]
    unfold gridValue
    simp only [Int.min_eq_right hshift, Dyadic.align, beq_eq_false_iff_ne.mpr hq,
      Bool.false_eq_true, if_false, Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one, hd]
    rw [← Nat.mul_assoc, hm]
    rfl
  · rw [signed_error]
    exact roundedMantissa_nearest x 24

#print axioms single_nearest_refinement
end Ax86.X87
