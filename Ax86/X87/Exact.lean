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

private def ieee (sign : Bool) (e f bias width : Nat) : Value :=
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
  let n := Int.ofNat (a.mant * 2^(a.exp - base).toNat)
  if a.neg then -n else n

def Dyadic.add (a b : Dyadic) (rc : Rounding) : Dyadic :=
  let e := min a.exp b.exp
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
  | empty | full | special | denormal | reservedPC | overflow | tiny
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
  else .ok (sign + BitVec.ofNat 32 ((q.unbiased+127).toNat * 2^23 + q.significand % 2^23))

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
