import Ax86.CaseStudies.Bully.SteeringDomain

namespace Ax86.CaseStudies.Bully.Steering
open X87

theorem parity_selection (s : State) (b : Bool) (ip : s.eip = 0x6138e9)
    (pf : s.flags.pf = some b) (code : BytesAt s.memory 0x6138e9 [0x7a,0x63]) :
    tick s = .ok {s with eip := if b then selectBackward else selectForward} := by
  have cert : FetchCertificate [] [0x7a,0x63] ⟨.branch 10 0x63,2⟩ :=
    .more rfl (.last rfl)
  apply tick_dispatch (p := ⟨.branch 10 0x63,2⟩)
  · rw [ip]; exact cert.fetch_ok code (by decide)
  · have hc : condition s.flags 10 = some b := by
      change (s.flags.pf.bind fun a => some (a != false)) = _
      rw [pf]; cases b <;> rfl
    simp only [dispatch,hc,ip]
    cases b <;> rfl

namespace Coefficient
def pc (back : Bool) : Address := if back then 0x61398f else 0x61392c
def address (back : Bool) : Address := if back then 0x9316f8 else 0x900d50
def bits (back : Bool) : BitVec 64 := if back then 0x401a000000000000 else 0x3fe3333340000000
def code (back : Bool) := ((if back then backward else forward).drop 10).take 6
def ea (back : Bool) : EffectiveAddress := { displacement := address back }
def packet (back : Bool) : Packet := ⟨.fp (.memDouble .mul (ea back)),6⟩
theorem cert (b : Bool) : FetchCertificate [] (code b) (packet b) := by
  cases b <;> exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.last rfl)))))

def coeff (b : Bool) : Extended :=
  if b then ⟨false,16385,0xd000000000000000⟩ else ⟨false,16382,0x99999a0000000000⟩
def factor (b : Bool) : Dyadic :=
  if b then ⟨false,0xd000000000000000,-61⟩ else ⟨false,0x99999a0000000000,-64⟩
theorem widened (b : Bool) :
    widen64 (bits b) = .ok (coeff b) ∧ finite (coeff b) = .ok (factor b) := by
  have chk : (widen64 (bits b)).toOption = some (coeff b) ∧
      (finite (coeff b)).toOption = some (factor b) := by cases b <;> decide
  constructor
  · have h := chk.1
    cases e : widen64 (bits b) <;> simp [e,Except.toOption] at h ⊢
    exact h
  · have h := chk.2
    cases e : finite (coeff b) <;> simp [e,Except.toOption] at h ⊢
    exact h

structure Entry (b : Bool) (s : State) (v : Extended) (x : Dyadic) (p : Nat) : Prop where
  ip : s.eip = pc b
  bytes : BytesAt s.memory (pc b) (code b)
  literal : s.memory.read64 (address b) = some (bits b)
  top : s.fpu.st 0 = some v
  valid : finite v = .ok x
  ready : Ready s.fpu
  precisionOK : precision s.fpu.control = some p
  range : ExtendedRange (x.mul (factor b))
    (quantize (x.mul (factor b)) p (rounding s.fpu.control)) p

theorem multiply (b : Bool) (s : State) (v : Extended) (x : Dyadic) (p : Nat)
    (h : Entry b s v x p) :
    let a := x.mul (factor b)
    let q := quantize a p (rounding s.fpu.control)
    ∃ z, tick s = .ok {s with fpu := roundedTop s.fpu z q, eip := pc b + 6} ∧
      finite z = .ok (expanded a q p) := by
  obtain ⟨z,hz,fin⟩ := extended_normal h.range
  have rd : readDouble s (ea b) = .ok (coeff b) := by
    have he : (ea b).eval s = address b := by simp [ea,EffectiveAddress.eval]
    simp [readDouble,he,h.literal,(widened b).1]
  have hc := calculate_top s.fpu .mul v (coeff b) z x (factor b) p
    h.top h.valid (widened b).2 h.precisionOK h.ready hz
  have he := double_transfer s (ea b) .mul _ _ h.ready rd hc
  refine ⟨z,?_,fin⟩
  apply tick_dispatch (p := packet b)
  · rw [h.ip]
    exact (cert b).fetch_ok h.bytes (by cases b <;> decide)
  · simp only [packet,dispatch,he,h.ip]
    rfl

#print axioms multiply
end Coefficient
end Ax86.CaseStudies.Bully.Steering
