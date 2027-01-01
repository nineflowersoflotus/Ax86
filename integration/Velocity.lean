import Numerical
import LinearImpulse
import Ax86.CaseStudies.Bully.Damping

namespace Ax86.X87
open Bully.Physics
noncomputable section

def error2 (x : Dyadic) (p : ℕ) := budget x p + budget (intermediate x p) 24
theorem two_rounds {x p} (h : Range x p) (hp : 24 ≤ p ∧ p ≤ 64) :
    |realD (resultD x p) - realD x| ≤ error2 x p := by
  have hn : x.mant ≠ 0 := by
    intro e
    have w := h.wide
    rw [e,leading] at w
    omega
  have a : |realD (intermediate x p) - realD x| ≤ budget x p := by
    rw [intermediate,expanded_real _ _ _ (by omega) hp.2]
    exact quantized_real x p (by omega) hn h.wide
  have lo : 2^63 ≤ (intermediate x p).mant := h.ext.lower
  have nz : (intermediate x p).mant ≠ 0 := by omega
  have w : 24 ≤ leading (intermediate x p).mant (intermediate x p).mant + 1 := by
    rw [leading_eq _ _ le_rfl]
    have := (Nat.le_log2 nz).mpr lo
    omega
  have b : |realD (resultD x p) - realD (intermediate x p)| ≤ budget (intermediate x p) 24 :=
    quantized_real _ _ (by decide) nz w
  unfold error2
  rw [abs_le] at a b ⊢
  constructor <;> linarith

theorem Config.bounds {s p} (h : Config s p) : 24 ≤ p ∧ p ≤ 64 := by
  have pc := h.pc
  unfold precision at pc
  split at pc <;> simp_all only [Option.some.injEq,reduceCtorEq] <;> omega

def vec (x y : Word32) : Vec2 := ⟨realD (decoded32 x),realD (decoded32 y)⟩
def represents (m : Memory) (a b : Address) (v : Vec2) : Prop :=
  ∃ u w x y, m.read32 a = some u ∧ m.read32 b = some w ∧
    binary32 u = .finite x ∧ binary32 w = .finite y ∧ v = ⟨realD x,realD y⟩

theorem vector_bound (e : Vec2) (x y : ℝ) (hx : |e.x| ≤ x) (hy : |e.y| ≤ y) :
    speed e ≤ Real.sqrt (x^2+y^2) := by
  apply Real.sqrt_le_sqrt
  unfold normSq
  exact add_le_add (by simpa using pow_le_pow_left₀ (abs_nonneg e.x) hx 2)
    (by simpa using pow_le_pow_left₀ (abs_nonneg e.y) hy 2)

theorem triangle (v e : Vec2) (d : ℝ) (hd : 0 ≤ d) :
    speed (applyImpulse (applyImpulse ⟨0,0⟩ v d) e 1) ≤ d * speed v + speed e := by
  have hv := Real.sq_sqrt (normSq_nonneg v)
  have he := Real.sq_sqrt (normSq_nonneg e)
  have cs : dot v e ≤ speed v * speed e := by
    have sq : dot v e ^ 2 ≤ (speed v * speed e)^2 := by
      rw [mul_pow]
      unfold speed
      rw [hv,he]
      unfold normSq dot
      nlinarith [sq_nonneg (v.x*e.y-v.y*e.x)]
    exact le_of_sq_le_sq sq (by unfold speed; positivity)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by unfold speed; positivity,?_⟩
  have h := mul_le_mul_of_nonneg_left cs hd
  unfold speed at *
  rw [add_sq,mul_pow,hv,he]
  simp only [normSq,applyImpulse,dot] at *
  nlinarith

theorem recurrence (V : ℕ → ℝ) (d B : ℝ) (hd : 0 ≤ d) (lt : d < 1)
    (step : ∀ n, V (n+1) ≤ d*V n+B) (n : ℕ) :
    V n ≤ d^n * V 0 + B*(1-d^n)/(1-d) ∧ V n ≤ max (V 0) (B/(1-d)) := by
  have pos : 0 < 1-d := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · have h := mul_le_mul_of_nonneg_left ih.1 hd
      refine (step n).trans ((add_le_add h (le_refl B)).trans (le_of_eq ?_))
      rw [pow_succ]
      field_simp
      ring
    · let M := max (V 0) (B/(1-d))
      have h : B ≤ M*(1-d) := (div_le_iff₀ pos).mp (le_max_right _ _)
      have hm : d*V n ≤ d*M := mul_le_mul_of_nonneg_left ih.2 hd
      change V (n+1) ≤ M
      linarith [step n]
end
end Ax86.X87

namespace Ax86.CaseStudies.Bully.Velocity
open X87 Bully.Physics
noncomputable section
def radius (a b : Dyadic) (p : ℕ) := Real.sqrt ((error2 a p)^2 + (error2 b p)^2)

theorem impulse_squared {s x y j k p} (h : Impulse s x y j k p) :
    let v := vec x y
    let J := vec j k
    let a := opD .add j x
    let b := opD .add y k
    ∃ t e, runFuel 6 s = .ok t ∧
      represents t.memory (vx.eval s) (vy.eval s) (applyImpulse (applyImpulse v J 1) e 1) ∧
      |e.x| ≤ error2 a p ∧ |e.y| ≤ error2 b p ∧ speed e ≤ radius a b p ∧
      normSq (applyImpulse (applyImpulse v J 1) e 1) - normSq v =
        2 * dot v J + normSq J + 2 * dot (applyImpulse v J 1) e + normSq e := by
  obtain ⟨t,rt,post,_⟩ := linear_impulse_execution h
  obtain ⟨u,w,ru,rw',du,dw⟩ := post.output
  let a := opD .add j x
  let b := opD .add y k
  let e : Vec2 := ⟨realD (resultD a p)-realD a,realD (resultD b p)-realD b⟩
  have ha := two_rounds h.ax h.cfg.bounds
  have hb := two_rounds h.ay h.cfg.bounds
  refine ⟨t,e,rt,⟨u,w,_,_,ru,rw',du,dw,?_⟩,ha,hb,vector_bound e _ _ ha hb,?_⟩
  · have ea : realD a = realD (decoded32 j) + realD (decoded32 x) := real_add _ _ _
    have eb : realD b = realD (decoded32 y) + realD (decoded32 k) := real_add _ _ _
    change applyImpulse (applyImpulse (vec x y) (vec j k) 1) e 1 =
      ⟨realD (resultD a p),realD (resultD b p)⟩
    simp only [applyImpulse,vec,e,ea,eb,Vec2.mk.injEq]
    constructor <;> ring
  · have u1 := impulse_normSq_delta (vec x y) (vec j k) 1
    have u2 := impulse_normSq_delta (applyImpulse (vec x y) (vec j k) 1) e 1
    linarith

theorem damping_contraction {s x y l p} (h : Damping s x y l p)
    (hl : 0 ≤ realD (decoded32 l)) :
    let d := realD (decoded32 l)
    let v := vec x y
    let a := opD .mul x l
    let b := opD .mul l y
    ∃ t e z, runFuel 9 s = .ok t ∧ represents t.memory (bx.eval s) (byField.eval s) z ∧
      z = applyImpulse (applyImpulse ⟨0,0⟩ v d) e 1 ∧
      |e.x| ≤ error2 a p ∧ |e.y| ≤ error2 b p ∧ speed e ≤ radius a b p ∧
      speed z ≤ d * speed v + radius a b p ∧
      normSq z ≤ (d * speed v + radius a b p)^2 ∧
      (radius a b p < (1-d)*speed v → speed z < speed v) := by
  obtain ⟨t,rt,post,_⟩ := velocity_damping_execution h
  obtain ⟨u,w,ru,rw',du,dw⟩ := post.output
  let a := opD .mul x l
  let b := opD .mul l y
  let e : Vec2 := ⟨realD (resultD a p)-realD a,realD (resultD b p)-realD b⟩
  let v := vec x y
  let d := realD (decoded32 l)
  let z := applyImpulse (applyImpulse ⟨0,0⟩ v d) e 1
  have ha := two_rounds h.ax h.cfg.bounds
  have hb := two_rounds h.ay h.cfg.bounds
  have bound : speed e ≤ radius a b p := vector_bound e _ _ ha hb
  have speedBound : speed z ≤ d * speed v + radius a b p :=
    (triangle v e d hl).trans (add_le_add le_rfl bound)
  refine ⟨t,e,z,rt,⟨u,w,_,_,ru,rw',du,dw,?_⟩,rfl,ha,hb,bound,speedBound,?_,?_⟩
  · have ea : realD a = realD (decoded32 x) * d := real_mul _ _
    have eb : realD b = d * realD (decoded32 y) := real_mul _ _
    change z = ⟨realD (resultD a p),realD (resultD b p)⟩
    simp only [z,v,applyImpulse,vec,e,ea,eb,Vec2.mk.injEq]
    constructor <;> ring
  · have hs := pow_le_pow_left₀ (show 0 ≤ speed z by unfold speed; positivity) speedBound 2
    rw [show speed z ^ 2 = normSq z from Real.sq_sqrt (normSq_nonneg z)] at hs
    exact hs
  · change radius a b p < (1-d)*speed v → speed z < speed v
    intro gap
    linarith

#print axioms impulse_squared
#print axioms damping_contraction
#print axioms X87.recurrence
end
end Ax86.CaseStudies.Bully.Velocity

namespace Ax86.CaseStudies.Bully.Velocity
open X87 Bully.Physics
noncomputable section

theorem impulse_upper {s x y j k p} (h : Impulse s x y j k p) (B : ℝ)
    (bound : speed (vec j k) ≤ B) :
    let E := radius (opD .add j x) (opD .add y k) p
    ∃ t z, runFuel 6 s = .ok t ∧ represents t.memory (vx.eval s) (vy.eval s) z ∧
      speed z ≤ speed (vec x y) + B + E ∧
      normSq z - normSq (vec x y) ≤ 2 * speed (vec x y) * (B+E) + (B+E)^2 := by
  obtain ⟨t,e,rt,obs,_,_,err,_⟩ := impulse_squared h
  let v := vec x y
  let J := vec j k
  let z := applyImpulse (applyImpulse v J 1) e 1
  let E := radius (opD .add j x) (opD .add y k) p
  have tri (u w : Vec2) : speed (applyImpulse u w 1) ≤ speed u + speed w := by
    have zero : applyImpulse ⟨0,0⟩ u 1 = u := by cases u; simp [applyImpulse]
    simpa only [zero,one_mul] using triangle u w 1 zero_le_one
  have h1 := tri v J
  have h2 : speed z ≤ speed (applyImpulse v J 1) + speed e := tri _ _
  change speed J ≤ B at bound
  change speed e ≤ E at err
  have up : speed z ≤ speed v + B + E := by linarith
  refine ⟨t,z,rt,obs,up,?_⟩
  have sq := pow_le_pow_left₀ (show 0 ≤ speed z by unfold speed; positivity) up 2
  have hz : speed z ^ 2 = normSq z := Real.sq_sqrt (normSq_nonneg z)
  have hv : speed v ^ 2 = normSq v := Real.sq_sqrt (normSq_nonneg v)
  change normSq z - normSq v ≤ 2 * speed v * (B+E) + (B+E)^2
  nlinarith

/-- Conditional order: impulse followed by damping in each interval. -/
theorem repeated_updates (V mid : ℕ → ℝ) (d B E : ℝ) (hd : 0 ≤ d) (lt : d < 1)
    (imp : ∀ n, mid n ≤ V n+B) (damp : ∀ n, V (n+1) ≤ d*mid n+E) (n : ℕ) :
    V n ≤ d^n * V 0 + (d*B+E)*(1-d^n)/(1-d) ∧
    V n ≤ max (V 0) ((d*B+E)/(1-d)) := by
  apply recurrence V d (d*B+E) hd lt _ n
  intro i
  linarith [damp i,mul_le_mul_of_nonneg_left (imp i) hd]

#print axioms impulse_upper
#print axioms repeated_updates
end
end Ax86.CaseStudies.Bully.Velocity
