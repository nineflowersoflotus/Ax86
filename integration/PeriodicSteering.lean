import SteeringAmplification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace Bully.Physics.Steering.Periodic

noncomputable section

def weight (b h : ℝ) : ℝ := (max 0 (min 1 b)) ^ h
def step (w T s : ℝ) : ℝ := clip ((1 - w) * s + w * T)
def block (w T : ℝ) (n : ℕ) (s : ℝ) : ℝ := (step w T)^[n] s
def q (w : ℝ) (n : ℕ) : ℝ := (1 - w) ^ n
def gain (w : ℝ) (n : ℕ) : ℝ := (1 - q w n) / (1 + q w n)
def amplitude (w U : ℝ) (n : ℕ) : ℝ := min 1 (U * gain w n)
def cycle (w U : ℝ) (n : ℕ) (s : ℝ) : ℝ := block w (-U) n (block w U n s)

variable {w U T s : ℝ} {n : ℕ}

theorem invariant (w T s : ℝ) : -1 ≤ step w T s ∧ step w T s ≤ 1 := by
  unfold step clip
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_fixed (hs : -1 ≤ s ∧ s ≤ 1) : clip s = s := by
  simp [clip, min_eq_right hs.2, max_eq_right hs.1]

theorem clip_odd (x : ℝ) : clip (-x) = -clip x := by
  unfold clip
  rcases le_total x (-1) with h | h
  · rw [min_eq_right (by linarith : x ≤ 1), max_eq_left h,
        min_eq_left (by linarith : 1 ≤ -x), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    ring
  · rcases le_total x 1 with k | k
    · rw [min_eq_right k, max_eq_right h, min_eq_right (by linarith : -x ≤ 1),
          max_eq_right (by linarith : -1 ≤ -x)]
    · rw [min_eq_left k, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
          min_eq_right (by linarith : -x ≤ 1), max_eq_left (by linarith : -x ≤ -1)]

theorem clip_lipschitz (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  have bound (a b : ℝ) : clip a - clip b ≤ |a - b| := by
    unfold clip
    have h := le_abs_self (a - b)
    have k := abs_nonneg (a - b)
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
      simp only [min_eq_right, min_eq_left, ha, hb] <;>
      apply sub_le_iff_le_add.mpr <;> apply max_le <;>
      linarith [le_max_left (-1 : ℝ) (min 1 b), le_max_right (-1 : ℝ) (min 1 b),
        le_max_left (-1 : ℝ) b, le_max_right (-1 : ℝ) b, le_max_right (-1 : ℝ) 1]
  apply abs_le.mpr
  constructor
  · have h := bound y x
    rw [abs_sub_comm] at h
    linarith
  · exact bound x y

theorem contraction (_hw : 0 ≤ w) (hw1 : w ≤ 1) (T a b : ℝ) :
    |step w T a - step w T b| ≤ (1 - w) * |a - b| := by
  unfold step
  apply (clip_lipschitz _ _).trans
  rw [show (1 - w) * a + w * T - ((1 - w) * b + w * T) = (1 - w) * (a - b) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hw1)]

theorem block_succ (w T : ℝ) (n : ℕ) (s : ℝ) :
    block w T (n + 1) s = step w T (block w T n s) :=
  Function.iterate_succ_apply' _ _ _

theorem block_bound (hw : 0 ≤ w) (hw1 : w ≤ 1) (T a b : ℝ) (n : ℕ) :
    |block w T n a - block w T n b| ≤ q w n * |a - b| := by
  induction n with
  | zero => simp [block, q]
  | succ n ih =>
    rw [block_succ, block_succ, q, pow_succ', mul_assoc]
    exact (contraction hw hw1 T _ _).trans
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hw1))

theorem block_odd (w T s : ℝ) (n : ℕ) : block w (-T) n (-s) = -block w T n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block_succ, block_succ, ih]
    unfold step
    rw [mul_neg, mul_neg, ← neg_add, clip_odd]

theorem q_range (hw : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) : 0 ≤ q w n ∧ q w n ≤ 1 :=
  ⟨pow_nonneg (sub_nonneg.mpr hw1) _, pow_le_one₀ (sub_nonneg.mpr hw1) (by linarith)⟩

theorem q_lt_one (hw : 0 < w) (hw1 : w ≤ 1) (hn : 0 < n) : q w n < 1 :=
  pow_lt_one₀ (sub_nonneg.mpr hw1) (by linarith) hn.ne'

/-- If the unprojected iterate has crossed a boundary, the target lies
    beyond that boundary and both the projected and free paths stay there. -/
theorem projected_step (hw : 0 ≤ w) (hw1 : w ≤ 1) (hs : -1 ≤ s ∧ s ≤ 1)
    (r : ℝ) (hq : 0 ≤ r ∧ r ≤ 1) :
    step w T (clip (r*s + (1-r)*T)) = clip ((1-w)*r*s + (1-(1-w)*r)*T) := by
  let z := r * s + (1 - r) * T
  have hz : (1-w) * r * s + (1 - (1-w) * r) * T = (1-w)*z + w*T := by
    unfold z
    ring
  rw [hz]
  change step w T (clip z) = clip ((1-w)*z + w*T)
  have hr := sub_nonneg.mpr hw1
  rcases lt_or_ge z (-1) with lo | lo
  · have ht : (1 - r) * (T + 1) ≤ 0 := by
      dsimp [z] at lo
      nlinarith [mul_nonneg hq.1 (show 0 ≤ s + 1 by linarith [hs.1])]
    have ht' : w * (T + 1) ≤ 0 := by
      rcases (sub_nonneg.mpr hq.2).eq_or_lt with he | he
      · have hq1 : r = 1 := by linarith
        dsimp [z] at lo
        rw [hq1] at lo
        linarith [hs.1]
      · exact mul_nonpos_of_nonneg_of_nonpos hw (nonpos_of_mul_nonpos_right ht he)
    have low (v : ℝ) (hv : v ≤ -1) : clip ((1-w)*v+w*T) = -1 := by
      unfold clip
      exact max_eq_left ((min_le_right _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hv hr]))
    rw [step, low z lo.le, low (clip z) (by unfold clip; exact max_le le_rfl ((min_le_right _ _).trans lo.le))]
  · rcases le_or_gt z 1 with hi | hi
    · rw [clip_fixed ⟨lo,hi⟩]
      rfl
    · have ht : 0 ≤ (1 - r) * (T - 1) := by
        dsimp [z] at hi
        nlinarith [mul_le_mul_of_nonneg_left hs.2 hq.1]
      have ht' : 0 ≤ w * (T - 1) := by
        rcases (sub_nonneg.mpr hq.2).eq_or_lt with he | he
        · have hq1 : r = 1 := by linarith
          dsimp [z] at hi
          rw [hq1] at hi
          linarith [hs.2]
        · exact mul_nonneg hw (nonneg_of_mul_nonneg_right ht he)
      have high (v : ℝ) (hv : 1 ≤ v) : clip ((1-w)*v+w*T) = 1 := by
        unfold clip
        rw [min_eq_left (by nlinarith [mul_le_mul_of_nonneg_left hv hr]), max_eq_right (by norm_num)]
      rw [step, high z hi.le, high (clip z) (by unfold clip; exact (le_min le_rfl hi.le).trans (le_max_right _ _))]



theorem block_closed (hw : 0 ≤ w) (hw1 : w ≤ 1) (hs : -1 ≤ s ∧ s ≤ 1) (n : ℕ) :
    block w T n s = clip (q w n * s + (1 - q w n) * T) := by
  induction n with
  | zero => simp [q, block, clip_fixed hs]
  | succ n ih =>
    rw [block_succ, ih, show q w (n+1) = (1-w) * q w n by rw [q, pow_succ', q]]
    exact projected_step hw hw1 hs _ (q_range hw hw1 n)

theorem gain_pos (hw : 0 < w) (hw1 : w ≤ 1) (hn : 0 < n) : 0 < gain w n :=
  div_pos (sub_pos.mpr (q_lt_one hw hw1 hn)) (by linarith [(q_range hw.le hw1 n).1])

theorem amplitude_range (hw : 0 < w) (hw1 : w ≤ 1) (hn : 0 < n) (hU : 0 ≤ U) :
    0 ≤ amplitude w U n ∧ amplitude w U n ≤ 1 :=
  ⟨le_min zero_le_one (mul_nonneg hU (gain_pos hw hw1 hn).le), min_le_left _ _⟩

theorem saturation_iff (hw : 0 < w) (hw1 : w ≤ 1) (_hn : 0 < n) :
    amplitude w U n = 1 ↔ 1 + q w n ≤ U * (1 - q w n) := by
  unfold amplitude gain
  rw [← mul_div_assoc, min_eq_left_iff, le_div_iff₀ (by linarith [(q_range hw.le hw1 n).1]),
      one_mul]

theorem saturation_threshold (hw : 0 < w) (hw1 : w ≤ 1) (hn : 0 < n) (hU : 0 ≤ U) :
    amplitude w U n = 1 ↔ q w n ≤ (U - 1) / (U + 1) := by
  rw [saturation_iff hw hw1 hn, le_div_iff₀ (by linarith : 0 < U + 1)]
  constructor <;> intro h <;> linarith

/-- The two reversal states in order, starting immediately before +U. -/
theorem periodic_orbit (hw : 0 < w) (hw1 : w ≤ 1) (hn : 0 < n) (hU : 0 ≤ U) :
    block w U n (-amplitude w U n) = amplitude w U n ∧
    block w (-U) n (amplitude w U n) = -amplitude w U n := by
  have ha := amplitude_range hw hw1 hn hU
  have hq := (q_range hw.le hw1 n).1
  have pos : block w U n (-amplitude w U n) = amplitude w U n := by
    rw [block_closed hw.le hw1 ⟨by linarith [ha.2], by linarith [ha.1]⟩]
    rcases le_total 1 (U * gain w n) with sat | unsat
    · have eq : amplitude w U n = 1 := min_eq_left sat
      have h := (saturation_iff hw hw1 hn).mp eq
      rw [eq, clip, min_eq_left (by linarith), max_eq_right (by norm_num)]
    · have eq : amplitude w U n = U * gain w n := min_eq_right unsat
      have balance : (1 + q w n) * amplitude w U n = U * (1 - q w n) := by
        rw [eq, gain, ← mul_div_assoc, mul_div_cancel₀ _ (by linarith : 1 + q w n ≠ 0)]
      rw [show q w n * -amplitude w U n + (1 - q w n) * U = amplitude w U n by
        linarith, clip_fixed ⟨by linarith [ha.1], ha.2⟩]
  refine ⟨pos, ?_⟩
  simpa only [neg_neg, pos] using block_odd w U (-amplitude w U n) n

def angular (scale stored : ℝ) : ℝ := -Real.arcsin stored * scale
end
end Bully.Physics.Steering.Periodic
