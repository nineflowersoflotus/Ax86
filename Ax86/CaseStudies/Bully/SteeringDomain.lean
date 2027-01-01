import Ax86.CaseStudies.Bully.SteeringGeneral
import Ax86.Refinement.FloatingPoint.Normal

namespace Ax86.CaseStudies.Bully.Steering
open X87

/-- Entry data only. Range checks below use arithmetic on these operands. -/
structure TailData where
  sign : Extended
  adj : Word32
  lat : Word32
  a : Extended
  x : Extended
  sd : Dyadic
  ad : Dyadic
  xd : Dyadic
  p : Nat
  adjLoad : widen adj = .ok a
  latLoad : widen lat = .ok x
  signFinite : finite sign = .ok sd
  adjFinite : finite a = .ok ad
  latFinite : finite x = .ok xd

namespace TailData
def mul (u : TailData) := u.sd.mul u.ad
def prod (u : TailData) := expanded u.mul (quantize u.mul u.p .nearestEven) u.p
def add (u : TailData) := u.prod.add u.xd .nearestEven
def sum (u : TailData) := expanded u.add (quantize u.add u.p .nearestEven) u.p
def store (u : TailData) := quantize u.sum 24 .nearestEven

structure Domain (u : TailData) : Prop where
  mulRange : ExtendedRange u.mul (quantize u.mul u.p .nearestEven) u.p
  addRange : ExtendedRange u.add (quantize u.add u.p .nearestEven) u.p
  storeRange : SingleRange u.sum u.store
  mulWide : u.p ≤ leading u.mul.mant u.mul.mant + 1
  addWide : u.p ≤ leading u.add.mant u.add.mant + 1

structure Entry (u : TailData) (s : State) : Prop where
  ip : s.eip = joinPC
  code : BytesAt s.memory joinPC common
  ready : Ready s.fpu
  operand : s.fpu.st 0 = some u.sign
  adj : s.memory.read32 (s.regs.read .esp + 0x24) = some u.adj
  lateral : s.memory.read32 (s.regs.read .esp + 0x7c) = some u.lat
  separated : ∀ i, i < common.length →
    Memory.Away32 (s.regs.read .esp+0x7c) (joinPC + BitVec.ofNat 32 i)
  pc : precision s.fpu.control = some u.p
  rc : rounding s.fpu.control = .nearestEven

theorem execution (u : TailData) (s : State) (h : u.Entry s) (d : u.Domain) :
    ∃ t w, runFuel 4 s = .ok t ∧ CommonPostcondition s t w ∧
      binary32 w = .finite ⟨u.sum.neg,u.store.significand,u.store.unbiased-23⟩ := by
  obtain ⟨v,hv,hfv⟩ := extended_normal d.mulRange
  obtain ⟨z,hz,hfz⟩ := extended_normal d.addRange
  obtain ⟨w,hw,hout⟩ := single_normal d.storeRange
  let n : CommonNumerics s.fpu.control :=
    ⟨u.sign,u.adj,u.lat,u.a,u.x,u.sd,u.ad,u.xd,u.p,v,u.prod,z,u.sum,w,
      u.adjLoad,u.latLoad,u.signFinite,u.adjFinite,u.latFinite,h.pc,
      by rw [h.rc]; exact hv, hfv, by rw [h.rc]; exact hz, hfz, by rw [h.rc]; exact hw⟩
  obtain ⟨t,ht,hp⟩ := steering_execution_general s n
    ⟨h.ip,h.code,h.ready,h.operand,h.adj,h.lateral,h.separated⟩
  exact ⟨t,w,ht,hp,hout⟩

#print axioms execution
end TailData
end Ax86.CaseStudies.Bully.Steering

namespace Ax86.CaseStudies.Bully.Steering.TailData
open X87

def signBits (negative : Bool) : Word32 := if negative then 0xffffffff else 1

theorem sign_load (neg : Bool) :
    finite (fromInt32 (signBits neg)) = .ok ⟨neg,2^63,-63⟩ := by
  have h : (finite (fromInt32 (signBits neg))).toOption = some ⟨neg,2^63,-63⟩ := by cases neg <;> decide
  cases e : finite (fromInt32 (signBits neg)) <;> simp [e,Except.toOption] at h ⊢
  exact h

/-- No explicit extended operands or successful decoding assumptions required. -/
def fromWords (neg : Bool) (adj lat : Word32) (p : Nat) (ha : Normal32 adj)
    (hx : Normal32 lat) : TailData :=
  ⟨fromInt32 (signBits neg),adj,lat,loaded32 adj,loaded32 lat,⟨neg,2^63,-63⟩,
    decoded32 adj,decoded32 lat,p,(normal_load ha).1,(normal_load hx).1,
    sign_load neg,(normal_load ha).2,(normal_load hx).2⟩
end Ax86.CaseStudies.Bully.Steering.TailData
