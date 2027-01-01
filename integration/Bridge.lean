import Numerical
import SteeringAmplification
import Ax86.CaseStudies.Bully.SteeringDomain

namespace Ax86.CaseStudies.Bully.Steering.TailData
open X87 Bully.Physics.Steering
noncomputable section

def ideal (u : TailData) := realD u.sd * realD u.ad + realD u.xd
def total (u : TailData) := budget u.mul u.p + budget u.add u.p + budget u.sum 24
def stored (u : TailData) := realD (compact u.sum u.store 24)

theorem total_error (u : TailData) (d : u.Domain) (pc : 24 ≤ u.p ∧ u.p ≤ 64) :
    |u.stored - u.ideal| ≤ u.total := by
  have hn : u.mul.mant ≠ 0 := by
    intro h
    have a := d.mulWide
    rw [h,leading] at a
    omega
  have ha : u.add.mant ≠ 0 := by
    intro h
    have a := d.addWide
    rw [h,leading] at a
    omega
  have lower : 2^63 ≤ u.sum.mant := d.addRange.lower
  have ns : u.sum.mant ≠ 0 := by omega
  have wide : 24 ≤ leading u.sum.mant u.sum.mant + 1 := by
    rw [leading_eq _ _ le_rfl]
    have := (Nat.le_log2 ns).mpr lower
    omega
  have em : |realD u.prod - realD u.sd * realD u.ad| ≤ budget u.mul u.p := by
    rw [← real_mul,prod,expanded_real _ _ _ (by omega) pc.2]
    exact quantized_real u.mul u.p (by omega) hn d.mulWide
  have ea : |realD u.sum - (realD u.prod + realD u.xd)| ≤ budget u.add u.p := by
    rw [← real_add _ _ .nearestEven,sum,expanded_real _ _ _ (by omega) pc.2]
    exact quantized_real u.add u.p (by omega) ha d.addWide
  have es : |u.stored - realD u.sum| ≤ budget u.sum 24 :=
    quantized_real _ _ (by decide) ns wide
  unfold total ideal
  rw [abs_le] at em ea es ⊢
  constructor <;> linarith

def Observed (s t : State) (v : ℝ) : Prop :=
  ∃ w z, CommonPostcondition s t w ∧ binary32 w = .finite z ∧ realD z = v

theorem machine_bound (u : TailData) (s : State) (h : u.Entry s) (d : u.Domain) :
    ∃ t, runFuel 4 s = .ok t ∧ Observed s t u.stored ∧ |u.stored-u.ideal| ≤ u.total := by
  obtain ⟨t,w,ht,hpost,hw⟩ := execution u s h d
  have pc := h.pc
  unfold precision at pc
  have bounds : 24 ≤ u.p ∧ u.p ≤ 64 := by
    split at pc <;> simp_all only [Option.some.injEq,reduceCtorEq] <;> omega
  exact ⟨t,ht,⟨w,_,hpost,hw,rfl⟩,total_error u d bounds⟩

/-- The original clip theorem is applied to a mathematical projection of the
    observed stores. No assertion about later machine instructions is made. -/
theorem paired_projection (f b : TailData) (sf sb : State)
    (hf : f.Entry sf) (hb : b.Entry sb) (df : f.Domain) (db : b.Domain)
    (gap : |f.ideal| + f.total + b.total < |b.ideal|) :
    ∃ tf tb, runFuel 4 sf = .ok tf ∧ runFuel 4 sb = .ok tb ∧
      Observed sf tf f.stored ∧ Observed sb tb b.stored ∧
      |f.stored| < |b.stored| ∧
      (|clip f.stored| < |clip b.stored| ↔ |f.stored| < 1) := by
  obtain ⟨tf,rf,of',ef⟩ := machine_bound _ _ hf df
  obtain ⟨tb,rb,ob,eb⟩ := machine_bound _ _ hb db
  have a := (abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans ef)).2
  have c := (abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans eb)).1
  have strict : |f.stored| < |b.stored| := by linarith
  refine ⟨tf,tb,rf,rb,of',ob,strict,?_⟩
  rw [clip_magnitude,clip_magnitude]
  constructor
  · intro h
    by_contra hn
    rw [min_eq_left (le_of_not_gt hn)] at h
    exact (not_lt.mpr (min_le_left _ _)) h
  · intro h
    rw [min_eq_right h.le]
    exact lt_min h strict

#print axioms machine_bound
#print axioms paired_projection
end
end Ax86.CaseStudies.Bully.Steering.TailData
