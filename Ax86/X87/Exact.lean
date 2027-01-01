import Ax86.X87.Stack
namespace Ax86.X87

/-- Magnitude is mant * 2^exp. Keep a separate sign even for zero. -/
structure Dyadic where
  neg : Bool
  mant : Nat
  exp : Int
  deriving Repr, DecidableEq

inductive Value where
  | finite (d : Dyadic)
  | infinity (neg : Bool)
  | nan (neg quiet : Bool) (payload : Nat)
  | unsupported
  deriving Repr, DecidableEq

def ieee (sign : Bool) (e f bias width : Nat) : Value :=
  if e == 2*bias+1 then
    if f == 0 then .infinity sign else .nan sign (f.testBit (width-1)) f
  else if e == 0 then .finite ⟨sign, f, 1 - (bias : Int) - width⟩
  else .finite ⟨sign, 2^width + f, (e : Int) - bias - width⟩

def binary32 (w : Word32) :=
  ieee w.msb (w.extractLsb' 23 8).toNat (w.extractLsb' 0 23).toNat 127 23

def binary64 (w : BitVec 64) :=
  ieee w.msb (w.extractLsb' 52 11).toNat (w.extractLsb' 0 52).toNat 1023 52

def Extended.value (x : Extended) : Value :=
  let e := x.exponent.toNat
  if e == 0 then .finite ⟨x.sign,x.significand.toNat,-16445⟩
  else if !x.significand.msb then .unsupported
  else ieee x.sign e (x.significand.toNat % 2^63) 16383 63

def precision (cw : Word16) : Option Nat :=
  match (cw.extractLsb' 8 2).toNat with
  | 0 => some 24
  | 2 => some 53
  | 3 => some 64
  | _ => none

def Dyadic.mul (a b : Dyadic) : Dyadic :=
  ⟨a.neg != b.neg, a.mant * b.mant, a.exp + b.exp⟩

def Dyadic.align (a : Dyadic) (base : Int) : Int :=
  if a.mant == 0 then 0 else
  let n := Int.ofNat (a.mant * 2^(a.exp - base).toNat)
  if a.neg then -n else n

/-- Ignore the arbitrary exponent of zero when aligning a pair. -/
def commonExponent (a b : Dyadic) : Int :=
  if a.mant == 0 then b.exp else if b.mant == 0 then a.exp else min a.exp b.exp

def Dyadic.add (a b : Dyadic) (rc : Rounding) : Dyadic :=
  let e := commonExponent a b
  let z := a.align e + b.align e
  let sign := if z == 0 then (if a.neg == b.neg then a.neg else rc == .down)
              else decide (z < 0)
  ⟨sign,z.natAbs,e⟩

/-- q is the retained magnitude, r/d the discarded fraction. -/
def increment (rc : Rounding) (neg : Bool) (q r d : Nat) : Bool :=
  match rc with
  | .nearestEven => decide (d < 2*r ∨ (d = 2*r ∧ q % 2 = 1))
  | .down => neg && r != 0
  | .up => !neg && r != 0
  | .towardZero => false

def rounded (rc : Rounding) (neg : Bool) (q r d : Nat) : Nat :=
  if increment rc neg q r d then q+1 else q

/-- Twice the absolute error, in units of 1/d ulp, is at most d. -/
theorem nearest_bound (neg : Bool) (q r d : Nat) (h : r < d) :
    2 * Int.natAbs ((rounded .nearestEven neg q r d : Int) * d -
      ((q : Int) * d + r)) ≤ d := by
  unfold rounded increment
  simp only [decide_eq_true_eq]
  split <;> (try simp [Int.add_mul]) <;> omega

theorem directed_bound (rc : Rounding) (neg : Bool) (q r d : Nat) (h : r < d) :
    Int.natAbs ((rounded rc neg q r d : Int) * d - ((q : Int) * d + r)) < d := by
  unfold rounded
  split
  · have nz : r ≠ 0 := by
      intro e
      subst r
      cases rc <;> simp_all [increment] <;> omega
    simp [Int.add_mul]; omega
  · omega

structure Quantized where
  significand : Nat
  unbiased : Int
  inexact : Bool
  increased : Bool
  deriving Repr

/-- Kernel-reducible bit scan. The fuel decreases in parallel with n. -/
def leading : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, n => if n < 2 then 0 else leading fuel (n/2) + 1

theorem leading_eq (fuel n : Nat) (h : n ≤ fuel) : leading fuel n = n.log2 := by
  induction fuel generalizing n with
  | zero => have : n = 0 := by omega
            subst n; rw [Nat.log2]; rfl
  | succ k ih =>
    rw [leading, Nat.log2]
    split <;> split <;> first | omega | rw [ih _ (by omega)]

/-- Round before exponent range checks. Stores always use destination precision. -/
def quantize (x : Dyadic) (p : Nat) (rc : Rounding) : Quantized :=
  if x.mant == 0 then ⟨0,0,false,false⟩ else
  let k := leading x.mant x.mant
  let d := 2^(k+1-p)
  let q := x.mant * 2^(p-(k+1)) / d
  let r := x.mant % d
  let z := rounded rc x.neg q r d
  let carry := z == 2^p
  ⟨if carry then z/2 else z, x.exp + k + (if carry then 1 else 0),
    r != 0, z != q⟩

inductive Limit where
  | empty | full | special | denormal | reservedPC | overflow | tiny | invalidDivision | zeroDivisor
  | pending | unmaskedPrecision | unknownStatus
  deriving Repr

def asExtended (x : Dyadic) (q : Quantized) (p : Nat) : Except Limit Extended :=
  if q.significand == 0 then .ok ⟨x.neg,0,0⟩
  else if x.exp + leading x.mant x.mant < -16382 then .error .tiny
  else if q.unbiased > 16383 then .error .overflow
  else .ok ⟨x.neg, BitVec.ofInt 15 (q.unbiased + 16383),
    BitVec.ofNat 64 (q.significand * 2^(64-p))⟩

def asSingle (x : Dyadic) (q : Quantized) : Except Limit Word32 :=
  let sign := if x.neg then 0x80000000 else 0
  if q.significand == 0 then .ok sign
  else if x.exp + leading x.mant x.mant < -126 then .error .tiny
  else if q.unbiased > 127 then .error .overflow
  else .ok (BitVec.ofBool x.neg ++ BitVec.ofNat 8 (q.unbiased+127).toNat ++
    BitVec.ofNat 23 q.significand)

end Ax86.X87

namespace Ax86.X87
/-- A grid point with value q*d + r is rounded to an integer multiple of d.
    Applies to exact aligned sums, products and stores before exponent packing. -/
theorem nearest_grid (n d : Nat) (pos : 0 < d) (neg : Bool) :
    2 * Int.natAbs ((rounded .nearestEven neg (n/d) (n%d) d : Int) * d - n) ≤ d := by
  have h := nearest_bound neg (n/d) (n%d) d (Nat.mod_lt n pos)
  have e : ((n/d : Nat) : Int) * d + (n%d : Nat) = (n : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_add, Nat.mul_comm, Nat.div_add_mod]
  rw [e] at h
  exact h

theorem compose_error (x y z : Int) (a b : Nat)
    (h₁ : (x-y).natAbs ≤ a) (h₂ : (y-z).natAbs ≤ b) : (x-z).natAbs ≤ a+b := by
  omega
end Ax86.X87

namespace Ax86.X87
/-- Binary64 normal values widen exactly, independently of PC and RC. -/
def normal64 (sign : Bool) (e : BitVec 11) (f : BitVec 52) : Extended :=
  ⟨sign, BitVec.ofNat 15 (e.toNat + 15360),
    BitVec.ofNat 64 ((2^52 + f.toNat) * 2^11)⟩

def widen64 (w : BitVec 64) : Except Unsupported Extended :=
  let e := w.extractLsb' 52 11
  let f := w.extractLsb' 0 52
  if e == 2047 then .error .special
  else if e == 0 then
    if f == 0 then .ok ⟨w.msb,0,0⟩ else .error .subnormal
  else .ok (normal64 w.msb e f)

theorem normal64_exact (sign : Bool) (e : BitVec 11) (f : BitVec 52)
    (lo : 0 < e.toNat) (hi : e.toNat < 2047) :
    let x := normal64 sign e f
    x.sign = sign ∧ (x.exponent.toNat : Int) - 16383 = (e.toNat : Int) - 1023 ∧
    x.significand.toNat = (2^52 + f.toNat) * 2^11 ∧
    0 < x.exponent.toNat ∧ x.exponent.toNat < 32767 := by
  simp only [normal64, BitVec.toNat_ofNat]
  have := f.isLt
  rw [Nat.mod_eq_of_lt (show e.toNat + 15360 < 2^15 by omega),
    Nat.mod_eq_of_lt (show (2^52 + f.toNat) * 2^11 < 2^64 by omega)]
  exact ⟨trivial, by omega, rfl, by omega, by omega⟩

/-- Signed m32int to extended: all 32-bit integers fit exactly. No PC rounding. -/
def fromInt32 (w : Word32) : Extended :=
  let n := w.toInt.natAbs
  if n == 0 then ⟨false,0,0⟩ else
  let k := leading n n
  ⟨w.msb, BitVec.ofNat 15 (16383+k), BitVec.ofNat 64 (n * 2^(63-k))⟩
end Ax86.X87

namespace Ax86.X87
/-- Exact integer widening in normalized components. The significand equals
    |w| shifted by 63-k and the unbiased exponent equals k, hence its value
    is w (rather than a PC-dependent approximation). -/
theorem fromInt32_exact (w : Word32) (hz : w.toInt ≠ 0) :
    let k := w.toInt.natAbs.log2
    let x := fromInt32 w
    x.sign = decide (w.toInt < 0) ∧
    x.exponent.toNat = 16383+k ∧
    x.significand.toNat = w.toInt.natAbs * 2^(63-k) ∧
    2^63 ≤ x.significand.toNat ∧ k ≤ 31 := by
  have hn : w.toInt.natAbs ≠ 0 := mt Int.natAbs_eq_zero.mp hz
  have nlt : w.toInt.natAbs < 2^32 := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hw := w.isLt
    split <;> omega
  have hk : w.toInt.natAbs.log2 < 32 := (Nat.log2_lt hn).2 nlt
  have hhi : w.toInt.natAbs < 2^(w.toInt.natAbs.log2+1) :=
    (Nat.log2_lt hn).1 (Nat.lt_succ_self _)
  have hlo : 2^w.toInt.natAbs.log2 ≤ w.toInt.natAbs := by
    apply Nat.le_of_not_gt
    intro h
    exact (Nat.lt_irrefl _) ((Nat.log2_lt hn).2 h)
  have he : w.toInt.natAbs.log2+1 + (63-w.toInt.natAbs.log2) = 64 := by omega
  have hm : w.toInt.natAbs * 2^(63-w.toInt.natAbs.log2) < 2^64 := by
    calc
      _ < 2^(w.toInt.natAbs.log2+1) * 2^(63-w.toInt.natAbs.log2) :=
        Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide))
      _ = _ := by rw [← Nat.pow_add, he]
  have hml : 2^63 ≤ w.toInt.natAbs * 2^(63-w.toInt.natAbs.log2) := by
    calc
      _ = 2^w.toInt.natAbs.log2 * 2^(63-w.toInt.natAbs.log2) := by
        rw [← Nat.pow_add, show w.toInt.natAbs.log2 + (63-w.toInt.natAbs.log2) = 63 by omega]
      _ ≤ _ := Nat.mul_le_mul_right _ hlo
  have hsign : w.msb = decide (w.toInt < 0) := by
    rw [BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond]
    have := w.isLt
    split <;> simp <;> omega
  simp only [fromInt32, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, if_false,
    leading_eq _ _ (Nat.le_refl _), BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 16383+w.toInt.natAbs.log2 < 2^15 by omega),
    Nat.mod_eq_of_lt hm]
  exact ⟨hsign,rfl,rfl,hml,by omega⟩
end Ax86.X87

namespace Ax86.X87
/-- Decode a successfully packed normal binary32 result. -/
theorem asSingle_value (x : Dyadic) (q : Quantized) (w : Word32)
    (h : asSingle x q = .ok w)
    (hs : 2^23 ≤ q.significand) (ht : q.significand < 2^24)
    (he : -126 ≤ q.unbiased) (hh : q.unbiased ≤ 127) :
    binary32 w = .finite ⟨x.neg,q.significand,q.unbiased-23⟩ := by
  unfold asSingle at h
  have nz : q.significand ≠ 0 := by omega
  simp only [beq_eq_false_iff_ne.mpr nz, Bool.false_eq_true, if_false] at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  have epos : 0 < (q.unbiased+127).toNat := by omega
  have emax : (q.unbiased+127).toNat < 255 := by omega
  have frac : q.significand % 2^23 = q.significand-2^23 := by omega
  have hsBit (neg : Bool) (e : BitVec 8) (f : BitVec 23) :
      (BitVec.ofBool neg ++ e ++ f).msb = neg ∧
      (BitVec.ofBool neg ++ e ++ f).extractLsb' 23 8 = e ∧
      (BitVec.ofBool neg ++ e ++ f).extractLsb' 0 23 = f := by
    bv_decide
  obtain ⟨sign,ex,fr⟩ := hsBit x.neg (BitVec.ofNat 8 (q.unbiased+127).toNat) (BitVec.ofNat 23 q.significand)
  unfold binary32
  rw [sign,ex,fr]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (q.unbiased+127).toNat < 2^8 by omega)]
  have ne255 : (q.unbiased+127).toNat ≠ 255 := by omega
  have ne0 : (q.unbiased+127).toNat ≠ 0 := by omega
  simp only [ieee, beq_eq_false_iff_ne.mpr ne255, beq_eq_false_iff_ne.mpr ne0,
    Bool.false_eq_true, if_false, frac]
  have hm : 2^23 + (q.significand-2^23) = q.significand := by omega
  rw [hm]
  have hex : ((q.unbiased+127).toNat : Int) - 127 - 23 = q.unbiased - 23 := by omega
  change Value.finite ⟨x.neg,q.significand,((q.unbiased+127).toNat : Int)-127-23⟩ = _
  rw [hex]

/-- A successful, normalized extended-precision pack has the specified exponent
    and exact scaled significand (the explicit integer bit is retained). -/
theorem asExtended_fields (x : Dyadic) (q : Quantized) (p : Nat) (v : Extended)
    (h : asExtended x q p = .ok v)
    (hs : 0 < q.significand) (hlo : -16382 ≤ q.unbiased) (hhi : q.unbiased ≤ 16383)
    (hm : q.significand * 2^(64-p) < 2^64) :
    v.sign = x.neg ∧ (v.exponent.toNat : Int) = q.unbiased+16383 ∧
    v.significand.toNat = q.significand * 2^(64-p) := by
  unfold asExtended at h
  simp only [beq_eq_false_iff_ne.mpr (by omega : q.significand ≠ 0), Bool.false_eq_true, if_false] at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Nat.mod_eq_of_lt hm]
  exact ⟨trivial, by omega, rfl⟩
end Ax86.X87
