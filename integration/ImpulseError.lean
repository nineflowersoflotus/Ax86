import Ax86.CaseStudies.Bully.InverseFlow
import Velocity
import Division
import ZigzagAcceleration
import Ax86.CaseStudies.Bully.ImpulseChain

namespace Ax86.X87
noncomputable section

def value32 (w : Word32) := realD (decoded32 w)

theorem reload {w d} (h : Normal32 w) (hd : binary32 w = .finite d) :
    value32 w = realD d := by
  have lo := h.lo
  have hi := h.hi
  simp only [binary32,ieee,show 2*127+1 = (255:ℕ) by decide,
    beq_eq_false_iff_ne.mpr (ne_of_lt hi),beq_eq_false_iff_ne.mpr (ne_of_gt lo),
    Bool.false_eq_true,if_false,Value.finite.injEq] at hd
  subst d
  let e : ℤ := ((w.extractLsb' 23 8).toNat : ℤ)-127
  have ex : e-23 = (40:ℕ) + (e-63) := by omega
  simp only [value32,decoded32,realD,scale_sign,Nat.cast_pow,Nat.cast_ofNat]
  unfold e at ex
  rw [ex,unit_add,unit_nat,mul_assoc]

theorem stored_error {d : Dyadic} {l : Word32}
    (wide : 2^63 ≤ d.mant) (normal : Normal32 l)
    (range : SingleRange d (quantize d 24 .nearestEven))
    (pack : asSingle d (quantize d 24 .nearestEven) = .ok l) :
    |value32 l - realD d| ≤ budget d 24 := by
  obtain ⟨u,hu,hd⟩ := single_normal range
  rw [pack] at hu
  cases hu
  rw [reload normal hd]
  have nz : d.mant ≠ 0 := by omega
  apply quantized_real d 24 (by decide) nz
  rw [leading_eq _ _ le_rfl]
  have := (Nat.le_log2 nz).mpr wide
  omega

theorem Product.error {l r w p} (h : Product l r w p) (hw : Normal32 w)
    (hp : 24 ≤ p ∧ p ≤ 64) :
    |value32 w - value32 l * value32 r| ≤ error2 (opD .mul l r) p := by
  rw [reload hw h.bits]
  have eq : realD (opD .mul l r) = value32 l * value32 r := real_mul _ _
  rw [← eq]
  exact two_rounds h.range hp

theorem propagate {l μ a j e R P A : ℝ} (hr : |l-μ| ≤ R) (hp : |j-l*a| ≤ P)
    (he : |e| ≤ A) : |j-μ*a+e| ≤ |a| * R + P + A := by
  rw [show j-μ*a+e = a*(l-μ)+(j-l*a)+e by ring]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hp)) he
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
end
end Ax86.X87

namespace Ax86.CaseStudies.Bully.Velocity
open X87 Bully.Physics
noncomputable section

def invBudget (b : Dyadic) (p : ℕ) :=
  unitAt (numerator.exp-b.exp-quotientShift numerator b p)/2 + budget (inverseD b p) 24

def component (b : Dyadic) (p : ℕ) (l a : Word32) (sum : Dyadic) :=
  |value32 a| * invBudget b p + error2 (opD .mul l a) p + error2 sum p

theorem inverse_error {s mass p a c d l j k z m0 m1 m2 m3}
    (e : Entry s mass p) (h : Inputs s (decoded32 mass) p a c d l j k z m0 m1 m2 m3) :
    |value32 l - 1 / value32 mass| ≤ invBudget (decoded32 mass) p := by
  have hp := e.cfg.bounds
  have hq := quotient_error numerator (decoded32 mass) p (by omega) h.nz rfl h.pos
  rw [show realD numerator = 1 by norm_num [realD,numerator,signedMant,unitAt],
    ← expanded_real _ _ _ (by omega) hp.2] at hq
  have hs := stored_error (d := inverseD (decoded32 mass) p) h.ext.lower h.x.left h.range h.pack
  unfold invBudget value32
  rw [add_comm]
  exact (abs_sub_le _ (realD (inverseD (decoded32 mass) p)) _).trans (add_le_add hs hq)

/-- The same horizontal fields are read at entry and after scratch setup.
    No disjointness is needed when an alias happens to preserve both values. -/
structure InitialXY (s : State) (x y : Word32) : Prop where
  rx : s.memory.read32 (vx.eval s) = some x
  ry : s.memory.read32 (vy.eval s) = some y

theorem raw_impulse {s mass p a c d l j k z m0 m1 m2 m3 x y}
    (entry : Entry s mass p) (h : Inputs s (decoded32 mass) p a c d l j k z m0 m1 m2 m3)
    (w : Finish s m3 x y j k p) (initial : InitialXY s x y) :
    let v := vec x y
    let J := vec a c
    let μ := 1 / value32 mass
    let X := component (decoded32 mass) p l a (opD .add j x)
    let Y := component (decoded32 mass) p l c (opD .add y k)
    ∃ t e, runFuel 19 s = .ok t ∧ t.eip = 0x46a840 ∧
      s.memory.read32 (vx.eval s) = some x ∧ s.memory.read32 (vy.eval s) = some y ∧
      represents t.memory (vx.eval s) (vy.eval s) (Contact.advance v J e μ 1) ∧
      |e.x| ≤ X ∧ |e.y| ≤ Y ∧ speed e ≤ Real.sqrt (X^2+Y^2) ∧
      normSq (Contact.advance v J e μ 1) - normSq v =
        Contact.delta v J μ + Contact.delta (applyImpulse v J μ) e 1 := by
  obtain ⟨f,r,i,_⟩ := prepared entry h w
  obtain ⟨t,u,ru,rep,hx,hy,_⟩ := impulse_squared i
  obtain ⟨t',ru',post,_⟩ := linear_impulse_execution i
  rw [ru] at ru'
  cases ru'
  have inv := inverse_error entry h
  have ex := propagate inv (h.x.error w.nj entry.cfg.bounds) hx
  have ey := propagate inv (h.y.error w.nk entry.cfg.bounds) hy
  let μ := 1 / value32 mass
  let e : Vec2 := ⟨value32 j-μ*value32 a+u.x,value32 k-μ*value32 c+u.y⟩
  refine ⟨t,e,joinRun r ru,post.ip,initial.rx,initial.ry,?_,ex,ey,vector_bound e _ _ ex ey,?_⟩
  · have eq : Contact.advance (vec x y) (vec a c) e μ 1 =
        applyImpulse (applyImpulse (vec x y) (vec j k) 1) u 1 := by
      simp only [Contact.advance,Contact.damp,applyImpulse,vec,e,value32,Vec2.mk.injEq]
      constructor <;> ring
    rw [eq]
    exact rep
  · rw [Contact.advance_delta]
    simp [Contact.damp,applyImpulse]

/-- Resolve acceleration in any orthonormal contact frame including
    the actual machine residual, without assuming a solver output. -/
theorem contact_test (v J e : Vec2) (μ : ℝ) (B : Contact.Frame) (hb : Contact.orthonormal B) :
    let inc := applyImpulse e J μ
    speed v < speed (Contact.advance v J e μ 1) ↔
      0 < 2 * dot (Contact.coordinates B v) (Contact.coordinates B inc) +
        normSq (Contact.coordinates B inc) := by
  have eq : Contact.advance v J e μ 1 = applyImpulse v (applyImpulse e J μ) 1 := by
    simp only [Contact.advance,Contact.damp,applyImpulse,Vec2.mk.injEq]
    constructor <;> ring
  rw [eq]
  simpa using Contact.horizontal_acceleration v (applyImpulse e J μ) 1 B hb

#print axioms raw_impulse
#print axioms contact_test
end
end Ax86.CaseStudies.Bully.Velocity

namespace Ax86.CaseStudies.Bully.Velocity
open X87 Bully.Physics
noncomputable section

/-- The acceleration test uses the actual increment, including the residual.
    The choice of frame is external to the machine block. -/
theorem contact_machine {s mass p a c d l j k z m0 m1 m2 m3 x y}
    (entry : Entry s mass p) (h : Inputs s (decoded32 mass) p a c d l j k z m0 m1 m2 m3)
    (w : Finish s m3 x y j k p) (initial : InitialXY s x y)
    (B : Contact.Frame) (hb : Contact.orthonormal B) :
    let v := vec x y
    let J := vec a c
    let μ := 1 / value32 mass
    ∃ t e, runFuel 19 s = .ok t ∧
      represents t.memory (vx.eval s) (vy.eval s) (Contact.advance v J e μ 1) ∧
      speed e ≤ Real.sqrt ((component (decoded32 mass) p l a (opD .add j x))^2 +
        (component (decoded32 mass) p l c (opD .add y k))^2) ∧
      (speed v < speed (Contact.advance v J e μ 1) ↔
        let u := Contact.coordinates B (applyImpulse e J μ)
        0 < 2 * dot (Contact.coordinates B v) u + normSq u) := by
  obtain ⟨t,e,rt,_,_,_,rep,_,_,bound,_⟩ := raw_impulse entry h w initial
  exact ⟨t,e,rt,rep,bound,contact_test _ _ _ _ B hb⟩

#print axioms contact_machine
end
end Ax86.CaseStudies.Bully.Velocity

namespace Ax86.CaseStudies.Bully.Velocity
open X87
noncomputable section

def increment (m : Memory) (addr : Address) (mass l a : Word32) (p : ℕ) :=
  ∃ w d, m.read32 addr = some w ∧ binary32 w = .finite d ∧
    |realD d - (1 / value32 mass) * value32 a| ≤
      |value32 a| * invBudget (decoded32 mass) p + error2 (opD .mul l a) p

theorem increment_bound {m : Memory} {addr mass l a w p}
    (hp : 24 ≤ p ∧ p ≤ 64)
    (hr : |value32 l - 1 / value32 mass| ≤ invBudget (decoded32 mass) p)
    (prod : Product l a w p) (read : m.read32 addr = some w) :
    increment m addr mass l a p := by
  have h := two_rounds prod.range hp
  have eq : realD (opD .mul l a) = value32 l * value32 a := real_mul _ _
  rw [eq] at h
  refine ⟨w,_,read,prod.bits,?_⟩
  simpa using propagate hr h (le_refl |(0:ℝ)|)

theorem all_products {s mass p a c d l j k z m0 m1 m2 m3}
    (entry : Entry s mass p) (h : Inputs s (decoded32 mass) p a c d l j k z m0 m1 m2 m3) :
    ∃ t, runFuel 13 s = .ok t ∧ t.eip = 0x46a820 ∧
      increment t.memory (dx.eval s) mass l a p ∧ increment t.memory (dy.eval s) mass l c p ∧
      increment t.memory (dz.eval s) mass l d p := by
  obtain ⟨g,r,cg⟩ := start entry h
  obtain ⟨f,rr,_,_,_,rj,rk,rz⟩ := products_execution cg
  have inv := inverse_error entry h
  exact ⟨_,joinRun r rr,rfl,increment_bound entry.cfg.bounds inv h.x rj,
    increment_bound entry.cfg.bounds inv h.y rk,increment_bound entry.cfg.bounds inv h.zed rz⟩
#print axioms all_products
end
end Ax86.CaseStudies.Bully.Velocity

namespace Ax86.CaseStudies.Bully.Velocity
open X87 VC

/-- The first two loads use ordinary execution. For every flag completion
    schedule on the remaining three instructions the actual stored and
    reloaded word satisfies the two-stage reciprocal rounding bound. -/
theorem inverse_schedule_error {s mass p a c d l j k z m0 m1 m2 m3}
    (e : Entry s mass p) (h : Inputs s (decoded32 mass) p a c d l j k z m0 m1 m2 m3)
    (pick : Schedule) :
    ∃ u t, runFuel 2 s = .ok u ∧ replay pick 3 u = .ok t ∧
      t.eip = 0x46a7fb ∧ t.memory.read32 (scale.eval s) = some l ∧
      t.fpu.st 0 = some (loaded32 l) ∧
      |value32 l - 1 / value32 mass| ≤ invBudget (decoded32 mass) p := by
  obtain ⟨g,run,ch⟩ := start e h
  obtain ⟨t,rr,post⟩ := InverseFlow.scheduled ch pick
  obtain ⟨w,pack,read,top⟩ := post.result
  rw [h.pack] at pack
  cases pack
  exact ⟨_,t,run,rr,post.ip,read,top,inverse_error e h⟩

#print axioms inverse_schedule_error
end Ax86.CaseStudies.Bully.Velocity
