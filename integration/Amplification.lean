import Bridge
import Ax86.CaseStudies.Bully.Coefficient
import Ax86.CaseStudies.Bully.SteeringJoin

namespace Ax86.CaseStudies.Bully.Steering
open X87 Bully.Physics.Steering
noncomputable section

namespace Coefficient
theorem constants :
    realD (factor false) = 5033165 / 8388608 ∧ realD (factor true) = 13 / 2 := by
  norm_num [realD,factor,signedMant,unitAt]

def Result (s : State) (a : ℝ) : Prop :=
  ∃ t z d, tick s = .ok t ∧ t.fpu.st 0 = some z ∧ finite z = .ok d ∧ realD d = a ∧
    t.memory = s.memory ∧ t.regs = s.regs ∧ t.eip = s.eip + 6

theorem observed_mul {b s v x p} (h : Entry b s v x p)
    (rc : rounding s.fpu.control = .nearestEven)
    (wide : p ≤ leading (x.mul (factor b)).mant (x.mul (factor b)).mant + 1) :
    ∃ a, Result s a ∧ |a - realD x * realD (factor b)| ≤ budget (x.mul (factor b)) p := by
  have pc := h.precisionOK
  unfold precision at pc
  have bounds : 24 ≤ p ∧ p ≤ 64 := by
    split at pc <;> simp_all only [Option.some.injEq,reduceCtorEq] <;> omega
  obtain ⟨z,hz,hf⟩ := multiply b s v x p h
  rw [rc] at hz hf
  have hn : (x.mul (factor b)).mant ≠ 0 := by
    intro e
    rw [e,leading] at wide
    omega
  refine ⟨_,⟨_,z,_,hz,roundedTop_st _ _ _,hf,rfl,rfl,rfl,?_⟩,?_⟩
  · simp only [h.ip]
  · rw [expanded_real _ _ _ (by omega) bounds.2, ← real_mul]
    exact quantized_real _ _ (by omega) hn wide

/-- Normalize the two observed coefficient products by the common positive
    input magnitude. The original real command theorem then applies to these
    effective gains. The executable power helper is outside this statement. -/
theorem effective_gain {sf sb vf vb xf xb pf pb}
    (hf : Entry false sf vf xf pf) (hb : Entry true sb vb xb pb)
    (rf : rounding sf.fpu.control = .nearestEven)
    (rb : rounding sb.fpu.control = .nearestEven)
    (wf : pf ≤ leading (xf.mul (factor false)).mant (xf.mul (factor false)).mant + 1)
    (wb : pb ≤ leading (xb.mul (factor true)).mant (xb.mul (factor true)).mant + 1)
    (x y f p : ℝ) (hy : 0 < y) (hd : |f| < 1) (hp : 0 < p)
    (af : realD xf = y * (1 - |f|)) (ab : realD xb = -(y * (1 - |f|)))
    (gap : budget (xf.mul (factor false)) pf + budget (xb.mul (factor true)) pb <
      (13/2 - 5033165/8388608) * (y * (1 - |f|))) :
    ∃ a b, Result sf a ∧ Result sb b ∧ |a| < |b| ∧
      let r := y * (1 - |f|)
      |command (|b|/r) (|a|/r) p x y f| < |command (|b|/r) (|a|/r) p x (-y) f| := by
  obtain ⟨a,ha,ea⟩ := observed_mul hf rf wf
  obtain ⟨b,hb',eb⟩ := observed_mul hb rb wb
  rw [af,constants.1] at ea
  rw [ab,constants.2] at eb
  have pos := mul_pos hy (sub_pos.mpr hd)
  have strict : |a| < |b| := by
    rw [abs_le] at ea eb
    apply abs_lt.mpr
    constructor <;> linarith [neg_le_abs b]
  refine ⟨a,b,ha,hb',strict,?_⟩
  exact backward_steering_amplification (div_lt_div_of_pos_right strict pos)
    (div_nonneg (abs_nonneg _) pos.le) hp hy hd

#print axioms effective_gain
end Coefficient

namespace TailData
theorem joined_bound (u : TailData) (s : State) (back : Bool) (bits : Word32)
    (h : u.BeforeLoad s back bits) (d : u.Domain) :
    ∃ r t, runFuel (steps back + 4) s = .ok t ∧ Loaded s r ∧ Observed r t u.stored ∧
      |u.stored-u.ideal| ≤ u.total := by
  obtain ⟨r,hr,hl,he⟩ := load_join u s back bits h
  obtain ⟨t,ht,ho,err⟩ := machine_bound u r he d
  exact ⟨r,t,by rw [runFuel_append,hr]; exact ht,hl,ho,err⟩
#print axioms joined_bound
end TailData
end
end Ax86.CaseStudies.Bully.Steering
