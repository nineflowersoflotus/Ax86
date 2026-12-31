import Ax86.Core.Registers

/- Intel SDM Vol. 1 §§4.8, 8.1 and Vol. 2 FLD. This module models the
   data-stack effect in isolation. It assumes x87 enabled, no pending unmasked
   exception and no memory/segment faults. It does not update FIP/FDP/FOP.
   Errors mark the boundary of the model, not an architectural trap outcome. -/
namespace Ax86.X87

structure Extended where
  sign : Bool
  exponent : BitVec 15
  significand : BitVec 64  -- explicit integer bit
  deriving DecidableEq, Repr

inductive Rounding where
  | nearestEven | down | up | towardZero
  deriving DecidableEq, Repr

def rounding (control : Word16) : Rounding :=
  match (control.extractLsb' 10 2).toNat with
  | 0 => .nearestEven
  | 1 => .down
  | 2 => .up
  | _ => .towardZero

/-- Status word bits 0..7 are preserved by the supported exception-free
    loads. C0..C3 may be undefined, so no arbitrary bits are chosen for them. -/
structure Status where
  low : Word8 := 0
  c0 : Option Bool := none
  c1 : Option Bool := none
  c2 : Option Bool := none
  top : BitVec 3 := 0
  c3 : Option Bool := none
  busy : Bool := false

structure Stack where
  control : Word16 := 0x037f
  status : Status := {}
  slots : BitVec 3 → Option Extended := fun _ => none

def Stack.st (s : Stack) (i : BitVec 3) := s.slots (s.status.top + i)

inductive Unsupported where
  | occupiedDestination
  | subnormal
  | special
  deriving Repr

def normal32 (sign : Bool) (exp : Word8) (frac : BitVec 23) : Extended :=
  ⟨sign, BitVec.ofNat 15 (exp.toNat + 16256),
   BitVec.ofNat 64 ((2^23 + frac.toNat) * 2^40)⟩

def widen (w : Word32) : Except Unsupported Extended :=
  let e := w.extractLsb' 23 8
  let f := w.extractLsb' 0 23
  if e == 255 then .error .special
  else if e == 0 then
    if f == 0 then .ok ⟨w.msb, 0, 0⟩ else .error .subnormal
  else .ok (normal32 w.msb e f)

def push (s : Stack) (v : Extended) : Except Unsupported Stack :=
  let dst := s.status.top - 1
  match s.slots dst with
  | some _ => .error .occupiedDestination
  | none => .ok { s with
      status := { s.status with top := dst, c0 := none, c1 := some false, c2 := none, c3 := none }
      slots := fun i => if i = dst then some v else s.slots i }

def fld32 (s : Stack) (bits : Word32) : Except Unsupported Stack := do
  push s (← widen bits)

/-- Exact binary scaling: equal signs, equal unbiased exponents, and equal
    significands after multiplication by 2^40. Thus the normal load loses no bits. -/
theorem normal_exact (sign : Bool) (e : Word8) (f : BitVec 23)
    (lo : 0 < e.toNat) (hi : e.toNat < 255) :
    let x := normal32 sign e f
    x.sign = sign ∧ (x.exponent.toNat : Int) - 16383 = (e.toNat : Int) - 127 ∧
    x.significand.toNat = (2^23 + f.toNat) * 2^40 ∧
    0 < x.exponent.toNat ∧ x.exponent.toNat < 32767 := by
  simp only [normal32, BitVec.toNat_ofNat]
  have := f.isLt
  rw [Nat.mod_eq_of_lt (show e.toNat + 16256 < 2^15 by omega),
    Nat.mod_eq_of_lt (show (2^23 + f.toNat) * 2^40 < 2^64 by omega)]
  exact ⟨trivial, by omega, rfl, by omega, by omega⟩

theorem push_spec {s t : Stack} {v : Extended} (h : push s v = .ok t) :
    t.st 0 = some v ∧ t.status.top = s.status.top - 1 ∧ t.control = s.control ∧
    ∀ i, i ≠ t.status.top → t.slots i = s.slots i := by
  simp only [push] at h
  split at h
  · contradiction
  · cases h
    refine ⟨?_,rfl,rfl,?_⟩
    · simp [Stack.st]
    · intro i hi
      exact if_neg hi

theorem fld32_normal (s : Stack) (w : Word32)
    (lo : 0 < (w.extractLsb' 23 8).toNat) (hi : (w.extractLsb' 23 8).toNat < 255)
    (free : s.slots (s.status.top - 1) = none) :
    ∃ t, fld32 s w = .ok t ∧
      t.st 0 = some (normal32 w.msb (w.extractLsb' 23 8) (w.extractLsb' 0 23)) := by
  have ne0 : (w.extractLsb' 23 8) ≠ 0 := by intro h; rw [h] at lo; contradiction
  have ne255 : (w.extractLsb' 23 8) ≠ 255 := by
    intro h
    rw [h] at hi
    exact (by decide : ¬ (255#8).toNat < 255) hi
  have hw : widen w = .ok (normal32 w.msb (w.extractLsb' 23 8) (w.extractLsb' 0 23)) := by
    simp only [widen, beq_eq_false_iff_ne.mpr ne0, beq_eq_false_iff_ne.mpr ne255, Bool.false_eq_true, if_false]
  unfold fld32
  rw [hw]
  change ∃ t, push s _ = .ok t ∧ _
  simp only [push, free]
  exact ⟨_, rfl, by simp [Stack.st]⟩
end Ax86.X87
