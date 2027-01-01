import Ax86.Verification.X87.Scale
import Ax86.CaseStudies.Bully.VelocityBytes
import Ax86.Verification.X87.Division

namespace Ax86.CaseStudies.Bully.Velocity
open X87
def numerator : Dyadic := ⟨false,2^63,-63⟩
theorem reciprocal_bytes : (impulse.drop 8).take 2 = [0xde,0xf1] := rfl
theorem reciprocal_state {s : State} {u v : Extended} {b : Dyadic} {p : Nat}
    (ip : s.eip = 0x46a7f1) (code : BytesAt s.memory 0x46a7f1 [0xde,0xf1])
    (cfg : Config s.fpu p) (one : s.fpu.st 0 = some u) (mass : s.fpu.st 1 = some v)
    (hu : finite u = .ok numerator) (hv : finite v = .ok b)
    (pos : b.neg = false) (nz : b.mant ≠ 0)
    (bounds : ExtendedRange numerator (divideQ numerator b p .nearestEven) p)
    (lo : -16382 < (divideQ numerator b p .nearestEven).unbiased) :
    let q := divideQ numerator b p .nearestEven
    ∃ t z, tick s = .ok t ∧ t.eip = 0x46a7f3 ∧ t.memory = s.memory ∧ t.regs = s.regs ∧
      t.fpu.status.top = s.fpu.status.top+1 ∧ t.fpu.st 0 = some z ∧
      finite z = .ok (expanded numerator q p) ∧ Config t.fpu p ∧ t.flags = s.flags ∧ t.fpu.control = s.fpu.control ∧ t.fpu.st 7 = none := by
  let q := divideQ numerator b p .nearestEven
  obtain ⟨z,hz,hf⟩ := extended_normal bounds
  have nonzero : q.significand ≠ 0 := by
    intro eq
    have low : 2^63 ≤ q.significand * 2^(64-p) := bounds.lower
    rw [eq,Nat.zero_mul] at low
    omega
  change asExtended numerator q p = .ok z at hz
  have eqz : (⟨false,BitVec.ofInt 15 (q.unbiased+16383),
      BitVec.ofNat 64 (q.significand*2^(64-p))⟩ : Extended) = z := by
    simp only [asExtended,beq_eq_false_iff_ne.mpr nonzero,Bool.false_eq_true,if_false,
      if_neg (Int.not_lt.mpr bounds.before),if_neg (show ¬ q.unbiased > 16383 from Int.not_lt.mpr bounds.hi),Except.ok.injEq] at hz
    exact hz
  let g := dropTop (roundedStatus (s.fpu.put 1 z) q)
  have hd : divide s.fpu 1 true true = .ok g := by
    have h1 : (decide (q.unbiased < -16382)) = false := decide_eq_false (by change -16382 < q.unbiased at lo; omega)
    have h2 : (q.unbiased == -16382) = false := beq_eq_false_iff_ne.mpr (Ne.symm (Int.ne_of_lt lo))
    have h3 : ¬ q.unbiased > 16383 := Int.not_lt.mpr bounds.hi
    simp only [divide,if_true,operand,mass,one,hu,hv,Bind.bind,Except.bind,
      beq_eq_false_iff_ne.mpr nz,Bool.false_eq_true,if_false,cfg.pc,cfg.rc,
      show (numerator.mant == 0) = false by decide,
      show (numerator.neg != b.neg) = false by rw [pos]; rfl,
      Pure.pure,Except.pure]
    unfold q at h1 h2 h3 eqz
    simp only [h1,h2,Bool.false_and,Bool.false_or,Bool.false_eq_true,if_false,
      if_neg h3,eqz,finish_ready _ _ (put_ready _ _ _ cfg.ready),Except.bind,if_true]
    rfl
  have cert : FetchCertificate [] [0xde,0xf1] ⟨.fp (.divReg 1 true true),2⟩ := .more rfl (.last rfl)
  have fetchOK : fetch s.memory s.eip = .ok ⟨.fp (.divReg 1 true true),2⟩ := by
    rw [ip]; exact cert.fetch_ok code (by decide)
  refine ⟨_,z,fpTick fetchOK (divReg_transfer cfg.ready hd),?_,rfl,rfl,rfl,?_,hf,⟨rounded_ready (s.fpu.put 1 z) q (put_ready _ _ _ cfg.ready),cfg.pc,cfg.rc⟩,rfl,rfl,poppedFree (roundedStatus (s.fpu.put 1 z) q)⟩
  · change s.eip + 2 = _
    rw [ip]; rfl
  · change g.st 0 = _
    unfold g
    rw [pop_index _ _ (by decide),rounded_st]
    exact st_put _ 1 z

theorem reciprocal_tick {s : State} {u v : Extended} {b : Dyadic} {p : Nat}
    (ip : s.eip = 0x46a7f1) (code : BytesAt s.memory 0x46a7f1 [0xde,0xf1])
    (cfg : Config s.fpu p) (one : s.fpu.st 0 = some u) (mass : s.fpu.st 1 = some v)
    (hu : finite u = .ok numerator) (hv : finite v = .ok b)
    (pos : b.neg = false) (nz : b.mant ≠ 0)
    (bounds : ExtendedRange numerator (divideQ numerator b p .nearestEven) p)
    (lo : -16382 < (divideQ numerator b p .nearestEven).unbiased) :
    let q := divideQ numerator b p .nearestEven
    ∃ t z, tick s = .ok t ∧ t.eip = 0x46a7f3 ∧ t.memory = s.memory ∧ t.regs = s.regs ∧
      t.fpu.status.top = s.fpu.status.top+1 ∧ t.fpu.st 0 = some z ∧
      finite z = .ok (expanded numerator q p) := by
  obtain ⟨t,z,a,c,d,e,f,g,i,_⟩ := reciprocal_state ip code cfg one mass hu hv pos nz bounds lo
  exact ⟨t,z,a,c,d,e,f,g,i⟩
#print axioms reciprocal_tick
end Ax86.CaseStudies.Bully.Velocity
