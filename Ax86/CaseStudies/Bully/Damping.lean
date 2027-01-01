import Ax86.CaseStudies.Bully.Velocity
import Ax86.Verification.X87.StackSteps
namespace Ax86.CaseStudies.Bully.Velocity
open X87

structure Damping (s : State) (x y l : Word32) (p : Nat) : Prop where
  ip : s.eip = 0x614fc1
  cfg : Config s.fpu p
  free : s.fpu.slots (s.fpu.status.top-1) = none
  free2 : s.fpu.st 6 = none
  free3 : s.fpu.st 5 = none
  c0 : BytesAt s.memory 0x614fc1 d0
  c1 : BytesAt s.memory 0x614fc3 d1
  c2 : BytesAt s.memory 0x614fc7 d2
  c3 : BytesAt s.memory 0x614fc9 d3
  c4 : BytesAt s.memory 0x614fcb d4
  c5 : BytesAt s.memory 0x614fcd d5
  c6 : CodeAt s.memory 0x614fcf d6 (bx.eval s)
  c7 : CodeAt s.memory 0x614fd1 d7 (bx.eval s)
  c8 : CodeAt s.memory 0x614fd4 d8 (bx.eval s)
  rx : s.memory.read32 (bx.eval s) = some x
  ry : s.memory.read32 (byField.eval s) = some y
  rl : s.memory.read32 (scale.eval s) = some l
  nx : Normal32 x
  ny : Normal32 y
  nl : Normal32 l
  ax : Range (opD .mul x l) p
  ay : Range (opD .mul l y) p

theorem adjacentB (s : State) : Separate (bx.eval s) (byField.eval s) ∧
    Separate (byField.eval s) (bx.eval s) := by
  simp [Separate,Memory.Away32,bx,byField,field,EffectiveAddress.eval]
  <;> bv_decide (config := { enums := false })

theorem advance {s r t : State} {n : Nat} (h : tick s = .ok r) (hr : runFuel n r = .ok t) :
    runFuel (n+1) s = .ok t := by rw [runFuel,h]; exact hr

set_option maxHeartbeats 1000000
theorem velocity_damping_execution {s x y l p} (h : Damping s x y l p) :
    ∃ t, runFuel 9 s = .ok t ∧ PairPost s t (bx.eval s) (byField.eval s) 0x614fd7
      (resultD (opD .mul x l) p) (resultD (opD .mul l y) p) ∧
      t.fpu.status.top = s.fpu.status.top-1 ∧ t.fpu.st 0 = some (loaded32 l) := by
  obtain ⟨f1,r1,c1,z1,t1,w1,fr1⟩ := loadStep (a := bx) (n := 2) h.cfg h.free
    (by rw [h.ip]; exact d0cert.fetch_ok h.c0 (by decide)) h.rx h.nx
  let s1 : State := {s with fpu := f1,eip := 0x614fc3}
  unfold X87.next at r1
  rw [h.ip] at r1
  change tick s = .ok s1 at r1
  have a1 := pushed c1 w1 t1 z1 fr1
  have free : f1.slots (f1.status.top-1) = none := by
    rw [show f1.status.top-1 = f1.status.top+(1+6) by bv_decide (config := { enums := false })]
    exact (a1.rest 6 (by decide)).trans h.free2
  obtain ⟨f2,r2,c2,z2,t2,w2,fr2⟩ := loadStep (s := s1) (a := scale) c1 free
    (d1cert.fetch_ok h.c1 (by decide)) h.rl h.nl
  let s2 := next s1 f2 4
  have a2 := pushed c2 w2 t2 z2 fr2
  have free' : f2.st 7 = none :=
    (a2.rest 6 (by decide)).trans ((a1.rest 5 (by decide)).trans h.free3)
  obtain ⟨f3,r3,a3⟩ := dupStep (s := s2) c2 free' z2 (d2cert.fetch_ok h.c2 (by decide))
  let s3 := next s2 f3 2
  have two : f3.st 2 = some (loaded32 x) :=
    (a3.rest 1 (by decide)).trans ((a2.rest 0 (by decide)).trans z1)
  obtain ⟨v,u,hv,hfin,hw,hx⟩ := h.ax.pack
  obtain ⟨f4,r4,c4,w4,t4,z4,o4⟩ := mulPop (s := s3) a3.cfg two a3.zero
    (normal_load h.nx).2 (normal_load h.nl).2 (d3cert.fetch_ok h.c3 (by decide)) hv
  let s4 := next s3 f4 2
  have zz : f4.st 0 = some (loaded32 l) := z4.trans ((a3.rest 0 (by decide)).trans z2)
  obtain ⟨f5,r5,c5,w5,t5,z5,o5⟩ := exchangeStep (s := s4) c4 zz o4
    (d4cert.fetch_ok h.c4 (by decide))
  let s5 := next s4 f5 2
  obtain ⟨m,hu⟩ := Memory.write32_exists h.rx u
  have rc : rounding s5.fpu.control = .nearestEven := c5.rc
  have he := store_transfer s5 bx v _ u m true c5.ready z5 hfin (by rw [rc]; exact hw) hu
  rw [rc] at he
  let q := storeQ (opD .mul x l) p
  let f6 := dropTop (roundedStatus f5 q)
  let s6 : State := {s with fpu := f6,memory := m,eip := 0x614fcf}
  have r6 : tick s5 = .ok s6 := fpTick (s := s5) (d5cert.fetch_ok h.c5 (by decide)) he
  have c6 : Config f6 p := ⟨rounded_ready f5 q c5.ready,c5.pc,c5.rc⟩
  have z6 : f6.st 0 = some (loaded32 l) := (pop_index _ 0 (by decide)).trans o5
  have empty : f6.st 7 = none := by
    unfold f6 Stack.st dropTop
    simp only [show (roundedStatus f5 q).status.top+1+7 = (roundedStatus f5 q).status.top by bv_decide (config := { enums := false }),if_true]
  obtain ⟨f7,r7,a7⟩ := dupStep (s := s6) c6 empty z6
    (d6cert.fetch_ok (h.c6.afterWrite hu) (by decide))
  let s7 := next s6 f7 2
  have ry := (Memory.field_frame hu (adjacentB s).1).trans h.ry
  obtain ⟨g,o,b,r8,hb,hy,_,gc,gt,_,fr⟩ := arithmeticStore (s := s7) (a := byField)
    (dst := byField) a7.cfg a7.zero h.nl h.ny ry ry
    (d7cert.fetch_ok (h.c7.afterWrite hu) (by decide))
    (d8cert.fetch_ok (h.c8.afterWrite hu) (by decide)) h.ay
  let t : State := {s with fpu := g,memory := o,eip := 0x614fd7}
  have cw : g.control = s.fpu.control :=
    gc.trans (a7.cw.trans (w5.trans (w4.trans (a3.cw.trans (w2.trans w1)))))
  have tg : g.status.top = f6.status.top := by
    change g.status.top = f7.status.top+1 at gt
    rw [gt,a7.top]; change s6.fpu.status.top-1+1 = s6.fpu.status.top
    bv_decide (config := { enums := false })
  refine ⟨t,?_,pairWrites rfl rfl rfl cw hu hb hx hy (adjacentB s).2,?_,?_⟩
  · refine advance r1 (advance r2 (advance r3 (advance r4 (advance r5 (advance r6 (advance r7 ?_))))))
    exact r8
  · change g.status.top = _
    rw [tg]
    change f5.status.top+1 = _
    change f5.status.top = f4.status.top at t5
    change f4.status.top = f3.status.top+1 at t4
    have t3 : f3.status.top = f2.status.top-1 := a3.top
    change f2.status.top = f1.status.top-1 at t2
    rw [t5,t4,t3,t2,t1]; bv_decide (config := { enums := false })
  · change g.st 0 = _
    have ne : f7.status.top+1 ≠ f7.status.top := by bv_decide (config := { enums := false })
    change g.slots (g.status.top+0) = _
    change g.status.top = f7.status.top+1 at gt
    rw [gt,show f7.status.top+1+0 = f7.status.top+1 by bv_decide (config := { enums := false })]
    exact (fr _ ne).trans (show f7.st 1 = some (loaded32 l) from (a7.rest 0 (by decide)).trans z6)

#print axioms velocity_damping_execution
end Ax86.CaseStudies.Bully.Velocity
