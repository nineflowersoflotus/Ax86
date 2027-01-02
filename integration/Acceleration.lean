import Ax86.CaseStudies.Bully.ImpulseImage
import ImpulseError

namespace Ax86.CaseStudies.Bully.Velocity
open X87 VC Bully.Physics
noncomputable section

theorem reverse_speed (v e : Vec2) :
    speed v ≤ speed (applyImpulse v e 1) + speed e := by
  let u := applyImpulse v e 1
  let neg : Vec2 := ⟨-e.x,-e.y⟩
  have undo : applyImpulse (applyImpulse ⟨0,0⟩ u 1) neg 1 = v := by
    cases v; simp [u,neg,applyImpulse]
  have same : speed neg = speed e := by simp [speed,normSq,neg]
  simpa only [undo,same,one_mul] using triangle u neg 1 zero_le_one

/-- A strict margin beyond both component budgets survives the x87
    implementation and the two final binary32 velocity writes. -/
theorem scheduled_acceleration {s mass p a c d l j k z m0 m1 m2 m3 x y}
    (entry : Entry s mass p) (h : Inputs s (decoded32 mass) p a c d l j k z m0 m1 m2 m3)
    (w : Finish s m3 x y j k p) (initial : InitialXY s x y)
    (margin : speed (vec x y) + Real.sqrt
      ((component (decoded32 mass) p l a (opD .add j x))^2 +
       (component (decoded32 mass) p l c (opD .add y k))^2) <
        speed (applyImpulse (vec x y) (vec a c) (1 / value32 mass))) (pick : Schedule) :
    ∃ t out, replay pick 19 s = .ok t ∧ t.eip = 0x46a840 ∧ t.regs = s.regs ∧
      Frame (writes s) s.memory t.memory ∧
      represents t.memory (vx.eval s) (vy.eval s) out ∧ speed (vec x y) < speed out := by
  obtain ⟨t,e,run,ip,_,_,rep,_,_,bound,_⟩ := raw_impulse entry h w initial
  obtain ⟨g,rr⟩ := impulse_stable entry h w run pick s.flags
  obtain ⟨regs,frame⟩ := impulse_frame entry h w run
  let u := applyImpulse (vec x y) (vec a c) (1/value32 mass)
  have eq : Contact.advance (vec x y) (vec a c) e (1/value32 mass) 1 = applyImpulse u e 1 := by
    simp [Contact.advance,Contact.damp,u,applyImpulse]
  rw [eq] at rep
  refine ⟨{t with flags := g},_,rr,ip,regs,frame,rep,?_⟩
  have up := reverse_speed u e
  unfold u at up ⊢
  linarith only [margin,bound,up]

/-- The PE and initial-state version. Intermediate memories are constructed by
    the proof. Runtime mapping and the numerical margin remain explicit. -/
theorem image_acceleration {s : State} {mass p a c d l j k z x y}
    {file : ByteArray} {layout : Image.Layout}
    (_pe : Image.pe file = some layout)
    (bytes : Image.matchesAt (Image.code file layout) 0x46a7e9 horizontal = true)
    (loaded : ∀ addr w, Image.code file layout addr = some w → s.memory addr = some w)
    (h : HorizontalInput s mass p a c d l j k z x y)
    (margin : speed (vec x y) + Real.sqrt
      ((component (decoded32 mass) p l a (opD .add j x))^2 +
       (component (decoded32 mass) p l c (opD .add y k))^2) <
        speed (applyImpulse (vec x y) (vec a c) (1 / value32 mass))) (pick : Schedule) :
    ∃ t out, replay pick 19 s = .ok t ∧ t.eip = 0x46a840 ∧ t.regs = s.regs ∧
      Frame (writes s) s.memory t.memory ∧
      represents t.memory (vx.eval s) (vy.eval s) out ∧ speed (vec x y) < speed out := by
  obtain ⟨e,_,_,_,_,i,f⟩ := horizontal_inputs h (Image.loaded_block bytes loaded)
  exact scheduled_acceleration e i f ⟨h.rx,h.ry⟩ margin pick

#print axioms image_acceleration
#print axioms scheduled_acceleration
end
end Ax86.CaseStudies.Bully.Velocity
