import Ax86.CaseStudies.Bully.SteeringExecution
import Ax86.Refinement.FloatingPoint.Grid

namespace Ax86.CaseStudies.Bully.Steering
open X87
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

/-- Exact mathematical interpretation on the grid 2^-25. Cross multiplication
    avoids truncated division and does not use host floating-point arithmetic. -/
def represents (v : Value) (n : Int) : Prop := gridValue v (-25) n

def signed (negative : Bool) (n : Int) : Int := if negative then -n else n

/-- The mathematical 'adjusted' expression at |f| = |y| = 1/2.
    Units are 2^-25. The forward coefficient is 5033165/8388608,
    the backward coefficient is 13/2; the common factor is 1/4. -/
def idealMagnitude (back large : Bool) : Int :=
  (if large then 16777216 else 8388608) +
  (if back then 54525952 else 5033165)

def storedMagnitude (back large : Bool) : Int :=
  idealMagnitude back large - (if !back && large then 1 else 0)

theorem coefficient_values :
    represents (binary64 0x3fe3333340000000) (4*5033165) ∧
    represents (binary64 0x401a000000000000) (4*54525952) := ⟨rfl,rfl⟩

/-- Entry operands and image-resident multiplier are checked before executing;
    every numerical numerator below has denominator 2^25. -/
theorem input_refinement (back negative large : Bool) :
    ∃ x f k y, (input back negative large).memory.read32 lateral = some x ∧
      (input back negative large).memory.read32 tmp = some f ∧
      (input back negative large).memory.read64
        (if back then 0x9316f8 else 0x900d50) = some k ∧
      (input back negative large).fpu.st 0 = some y ∧
      represents (binary32 x) (signed negative (if large then 16777216 else 8388608)) ∧
      represents (binary32 f) 16777216 ∧
      represents y.value (signed back 16777216) ∧
      represents (binary64 k) (4 * (if back then 54525952 else 5033165)) := by
  cases back <;> cases negative <;> cases large <;>
    exact ⟨_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Through the first binary32 store, these input families produce the exact
    signed adjustment magnitude. No intermediate precision flag is raised. -/
theorem exact_adjustment (back negative large : Bool) :
    ∃ t w, runFuel 6 (input back negative large) = .ok t ∧
      t.memory.read32 tmp = some w ∧ t.fpu.status.low = 0 ∧
      represents (binary32 w) (signed back (if back then 54525952 else 5033165)) := by
  cases back <;> cases negative <;> cases large <;>
    exact ⟨_,_,rfl,rfl,rfl,rfl⟩

theorem ideal_formula (back large : Bool) :
    4 * idealMagnitude back large =
      4 * (if large then 16777216 else 8388608) +
      4 * (if back then 54525952 else 5033165) := by
  cases back <;> cases large <;> decide

theorem stored_value (back negative large : Bool) :
    represents (binary32 (resultBits back negative large))
      (signed negative (storedMagnitude back large)) := by
  cases back <;> cases negative <;> cases large <;> rfl

theorem error_bound (back negative large : Bool) :
    (signed negative (storedMagnitude back large) -
      signed negative (idealMagnitude back large)).natAbs ≤ 1 := by
  cases back <;> cases negative <;> cases large <;> decide

theorem refinement (back negative large : Bool) :
    ∃ t w, runFuel (fuel back) (input back negative large) = .ok t ∧
      post back negative large t ∧ t.memory.read32 lateral = some w ∧
      represents (binary32 w) (signed negative (storedMagnitude back large)) ∧
      (signed negative (storedMagnitude back large) -
        signed negative (idealMagnitude back large)).natAbs ≤ 1 := by
  obtain ⟨t,ht,hp⟩ := steering_machine_correctness back negative large
  exact ⟨t,resultBits back negative large,ht,hp,hp.2.2.2.2.2,
    stored_value back negative large,error_bound back negative large⟩

/-- A two-execution, strict pre-power steering amplification result.
    This does not claim the subsequent transcendental helper or clipping. -/
theorem backward_adjusted_amplification (negative large : Bool) :
    ∃ tf tb wf wb,
      runFuel (fuel false) (input false negative large) = .ok tf ∧
      runFuel (fuel true) (input true negative large) = .ok tb ∧
      tf.memory.read32 lateral = some wf ∧ tb.memory.read32 lateral = some wb ∧
      represents (binary32 wf) (signed negative (storedMagnitude false large)) ∧
      represents (binary32 wb) (signed negative (storedMagnitude true large)) ∧
      (signed negative (storedMagnitude false large)).natAbs <
        (signed negative (storedMagnitude true large)).natAbs := by
  obtain ⟨tf,wf,hf,_,rf,vf,_⟩ := refinement false negative large
  obtain ⟨tb,wb,hb,_,rb,vb,_⟩ := refinement true negative large
  refine ⟨tf,tb,wf,wb,hf,hb,rf,rb,vf,vb,?_⟩
  cases negative <;> cases large <;> decide

#print axioms normal64_exact
#print axioms FPEncoding.decode
#print axioms steering_machine_correctness
#print axioms input_refinement
#print axioms exact_adjustment
#print axioms refinement
#print axioms backward_adjusted_amplification
end Ax86.CaseStudies.Bully.Steering
