import Ax86.CaseStudies.Bully.Damping
import Ax86.CaseStudies.Bully.Reciprocal
import Ax86.Verification.X87.Scale
namespace Ax86.CaseStudies.Bully.Velocity
open X87
def rawX := field .esp 0xc0
def rawY := field .esp 0xc4
def rawZ := field .esp 0xc8
def dz := field .esp 12
def q0 : List Word8 := [0xd9,0x5c,0x24,0x10]
theorem q0cert : FetchCertificate [] q0 ⟨.fp (.store scale true),4⟩ :=
  .more rfl (.more rfl (.more rfl (.last rfl)))
def q1 : List Word8 := [0xd9,0x44,0x24,0x10]
theorem q1cert : FetchCertificate [] q1 ⟨.fp (.load scale),4⟩ :=
  .more rfl (.more rfl (.more rfl (.last rfl)))
def q2 : List Word8 := [0xd9,0xc0]
theorem q2cert : FetchCertificate [] q2 ⟨.fp (.dup 0),2⟩ :=
  .more rfl (.last rfl)
def q3 : List Word8 := [0xd8,0x8c,0x24,0xc0,0x0,0x0,0x0]
theorem q3cert : FetchCertificate [] q3 ⟨.fp (.mem .mul rawX),7⟩ :=
  .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.last rfl))))))
def q4 : List Word8 := [0xd9,0x5c,0x24,0x4]
theorem q4cert : FetchCertificate [] q4 ⟨.fp (.store dx true),4⟩ :=
  .more rfl (.more rfl (.more rfl (.last rfl)))
def q5 : List Word8 := [0xd9,0xc0]
theorem q5cert : FetchCertificate [] q5 ⟨.fp (.dup 0),2⟩ :=
  .more rfl (.last rfl)
def q6 : List Word8 := [0xd8,0x8c,0x24,0xc4,0x0,0x0,0x0]
theorem q6cert : FetchCertificate [] q6 ⟨.fp (.mem .mul rawY),7⟩ :=
  .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.last rfl))))))
def q7 : List Word8 := [0xd9,0x5c,0x24,0x8]
theorem q7cert : FetchCertificate [] q7 ⟨.fp (.store dy true),4⟩ :=
  .more rfl (.more rfl (.more rfl (.last rfl)))
def q8 : List Word8 := [0xd8,0x8c,0x24,0xc8,0x0,0x0,0x0]
theorem q8cert : FetchCertificate [] q8 ⟨.fp (.mem .mul rawZ),7⟩ :=
  .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.last rfl))))))
def q9 : List Word8 := [0xd9,0x5c,0x24,0xc]
theorem q9cert : FetchCertificate [] q9 ⟨.fp (.store dz true),4⟩ :=
  .more rfl (.more rfl (.more rfl (.last rfl)))
theorem qslice : (impulse.drop 10).take 45 = q0 ++ q1 ++ q2 ++ q3 ++ q4 ++ q5 ++ q6 ++ q7 ++ q8 ++ q9 := rfl

def inverseD (b : Dyadic) (p : Nat) :=
  expanded numerator (divideQ numerator b p .nearestEven) p

/-- The four memory witnesses describe mapped scratch writes. All other
    addresses and arithmetic certificates refer to the input state. -/
structure Inputs (s : State) (b : Dyadic) (p : Nat) (a c d l j k z : Word32)
    (m0 m1 m2 m3 : Memory) : Prop where
  pos : b.neg = false
  nz : b.mant ≠ 0
  ext : ExtendedRange numerator (divideQ numerator b p .nearestEven) p
  lo : -16382 < (divideQ numerator b p .nearestEven).unbiased
  range : SingleRange (inverseD b p) (quantize (inverseD b p) 24 .nearestEven)
  pack : asSingle (inverseD b p) (quantize (inverseD b p) 24 .nearestEven) = .ok l
  x : Product l a j p
  y : Product l c k p
  zed : Product l d z p
  w0 : s.memory.write32 (scale.eval s) l = some m0
  w1 : m0.write32 (dx.eval s) j = some m1
  w2 : m1.write32 (dy.eval s) k = some m2
  w3 : m2.write32 (dz.eval s) z = some m3
  rx : s.memory.read32 (rawX.eval s) = some a
  ry : s.memory.read32 (rawY.eval s) = some c
  rz : s.memory.read32 (rawZ.eval s) = some d
  divCode : BytesAt s.memory 0x46a7f1 [0xde,0xf1]
  c0 : BytesAt s.memory 0x46a7f3 q0
  c1 : BytesAt m0 0x46a7f7 q1
  c2 : BytesAt m0 0x46a7fb q2
  c3 : BytesAt m0 0x46a7fd q3
  c4 : BytesAt m0 0x46a804 q4
  c5 : BytesAt m1 0x46a808 q5
  c6 : BytesAt m1 0x46a80a q6
  c7 : BytesAt m1 0x46a811 q7
  c8 : BytesAt m2 0x46a815 q8
  c9 : BytesAt m2 0x46a81c q9

structure Chain (s : State) (b : Dyadic) (p : Nat) (a c d l j k z : Word32)
    (m0 m1 m2 m3 : Memory) : Prop extends Inputs s b p a c d l j k z m0 m1 m2 m3 where
  ip : s.eip = 0x46a7f1
  cfg : Config s.fpu p
  operands : ∃ u v, s.fpu.st 0 = some u ∧ s.fpu.st 1 = some v ∧
    finite u = .ok numerator ∧ finite v = .ok b

theorem scratch (s : State) :
    Separate (scale.eval s) (rawX.eval s) ∧ Separate (scale.eval s) (rawY.eval s) ∧
    Separate (scale.eval s) (rawZ.eval s) ∧ Separate (dx.eval s) (rawY.eval s) ∧
    Separate (dx.eval s) (rawZ.eval s) ∧ Separate (dy.eval s) (rawZ.eval s) ∧
    Separate (dy.eval s) (dx.eval s) ∧ Separate (dz.eval s) (dx.eval s) ∧
    Separate (dz.eval s) (dy.eval s) := by
  simp [Separate,Memory.Away32,scale,dx,dy,dz,rawX,rawY,rawZ,field,EffectiveAddress.eval]
  <;> bv_decide (config := { enums := false })

theorem joinRun {n m : Nat} {s t u : State} (a : runFuel n s = .ok t)
    (b : runFuel m t = .ok u) : runFuel (n+m) s = .ok u := by
  rw [runFuel_append,a]; exact b

theorem freeSlot {f : Stack} (h : f.st 7 = none) :
    f.slots (f.status.top-1) = none := by
  rw [show f.status.top-1 = f.status.top+7 by bv_decide (config := { enums := false })]
  exact h

set_option maxHeartbeats 1500000
theorem products_stable {s b p a c d l j k z m0 m1 m2 m3}
    (h : Chain s b p a c d l j k z m0 m1 m2 m3) :
    ∃ f, Stable 11 s {s with fpu := f, memory := m3, eip := 0x46a820} ∧ runFuel 11 s = .ok {s with fpu := f, memory := m3, eip := 0x46a820} ∧
      Config f p ∧ f.st 7 = none ∧ f.control = s.fpu.control ∧
      m3.read32 (dx.eval s) = some j ∧ m3.read32 (dy.eval s) = some k ∧
      m3.read32 (dz.eval s) = some z := by
  obtain ⟨u,v,one,mass,hu,hv⟩ := h.operands
  obtain ⟨t,r,rt,ip,mem,regs,_,top,fin,cfg,flags,cw,free⟩ :=
    reciprocal_state h.ip h.divCode h.cfg one mass hu hv h.pos h.nz h.ext h.lo
  have eq : t = {s with eip := 0x46a7f3, fpu := t.fpu} := by
    cases t; simp only [State.mk.injEq]; exact ⟨regs,ip,flags,mem,trivial⟩
  let t0 : State := {s with eip := 0x46a7f3, fpu := t.fpu}
  have r0 : tick s = .ok t0 := rt.trans (congrArg Except.ok eq)
  obtain ⟨f1,r1,c1,w1,_,e1,_,old⟩ := storePop (s := t0) cfg top fin h.pack
    (q0cert.fetch_ok h.c0 (by decide)) h.w0
  let t1 : State := {s with fpu := f1,memory := m0,eip := 0x46a7f7}
  obtain ⟨f2,r2,c2,z2,tp,w2,fr⟩ := loadStep (s := t1) c1 (freeSlot e1)
    (q1cert.fetch_ok h.c1 (by decide)) (Memory.read32_write32 h.w0) h.x.left
  let t2 := next t1 f2 4
  obtain ⟨sa,sb,sc,sd,se,sf,sg,sh,si⟩ := scratch s
  have rx := (Memory.field_frame h.w0 sa).trans h.rx
  have ry := (Memory.field_frame h.w1 sd).trans ((Memory.field_frame h.w0 sb).trans h.ry)
  have rz := (Memory.field_frame h.w2 sf).trans ((Memory.field_frame h.w1 se).trans
    ((Memory.field_frame h.w0 sc).trans h.rz))
  have e2 : f2.st 7 = none := by
    have a2 := pushed c2 w2 tp z2 fr
    rw [show (7 : Index) = 1+6 by decide,a2.rest 6 (by decide)]
    -- FSTP frees ST(7), and the preceding division freed the next slot.
    exact old.trans free
  obtain ⟨f3,r3,a3⟩ := dupStep (s := t2) c2 e2 z2 (q2cert.fetch_ok h.c2 (by decide))
  let t3 := next t2 f3 2
  obtain ⟨f4,r4,c4,w4,_,e4,b4⟩ := mulStore (s := t3) (n := 7) a3.cfg a3.zero h.x
    (.inl ⟨rawX,rx,q3cert.fetch_ok h.c3 (by decide)⟩) (q4cert.fetch_ok h.c4 (by decide)) h.w1
  let t4 : State := {s with fpu := f4,memory := m1,eip := 0x46a808}
  have z4 : f4.st 0 = some (loaded32 l) := b4.trans ((a3.rest 0 (by decide)).trans z2)
  obtain ⟨f5,r5,a5⟩ := dupStep (s := t4) c4 e4 z4 (q5cert.fetch_ok h.c5 (by decide))
  let t5 := next t4 f5 2
  obtain ⟨f6,r6,c6,w6,_,_,b6⟩ := mulStore (s := t5) (n := 7) a5.cfg a5.zero h.y
    (.inl ⟨rawY,ry,q6cert.fetch_ok h.c6 (by decide)⟩) (q7cert.fetch_ok h.c7 (by decide)) h.w2
  let t6 : State := {s with fpu := f6,memory := m2,eip := 0x46a815}
  have z6 : f6.st 0 = some (loaded32 l) := b6.trans ((a5.rest 0 (by decide)).trans z4)
  obtain ⟨f7,r7,c7,w7,_,e7,_⟩ := mulStore (s := t6) (n := 7) c6 z6 h.zed
    (.inl ⟨rawZ,rz,q8cert.fetch_ok h.c8 (by decide)⟩) (q9cert.fetch_ok h.c9 (by decide)) h.w3
  have divFetch : fetch s.memory s.eip = .ok ⟨.fp (.divReg 1 true true),2⟩ := by
    rw [h.ip]
    have cert : FetchCertificate [] [0xde,0xf1] ⟨.fp (.divReg 1 true true),2⟩ := .more rfl (.last rfl)
    exact cert.fetch_ok h.divCode (by decide)
  have st0 := (Stable.one (.div ..) divFetch r0).1
  have st1 := (Stable.one (.store ..) (q0cert.fetch_ok h.c0 (by decide)) r1).1
  have st2 := (Stable.one (.load ..) (q1cert.fetch_ok h.c1 (by decide)) r2).1
  have st3 := (Stable.one (.dup ..) (q2cert.fetch_ok h.c2 (by decide)) r3).1
  have st4 := Stable.two (s := t3) (q3cert.fetch_ok h.c3 (by decide)) (.mem ..) (by simp)
    (q4cert.fetch_ok h.c4 (by decide)) r4
  have st5 := (Stable.one (.dup ..) (q5cert.fetch_ok h.c5 (by decide)) r5).1
  have st6 := Stable.two (s := t5) (q6cert.fetch_ok h.c6 (by decide)) (.mem ..) (by simp)
    (q7cert.fetch_ok h.c7 (by decide)) r6
  have st7 := Stable.two (s := t6) (q8cert.fetch_ok h.c8 (by decide)) (.mem ..) (by simp)
    (q9cert.fetch_ok h.c9 (by decide)) r7
  have stable := ((((((st0.join st1).join st2).join st3).join st4).join st5).join st6).join st7
  refine ⟨f7,stable,?_,c7,e7,w7.trans (w6.trans (a5.cw.trans (w4.trans (a3.cw.trans
    (w2.trans (w1.trans cw)))))),?_,?_,Memory.read32_write32 h.w3⟩
  · exact advance r0 (advance r1 (advance r2 (advance r3
      (joinRun r4 (advance r5 (joinRun r6 r7))))))
  · rw [Memory.field_frame h.w3 sh,Memory.field_frame h.w2 sg,Memory.read32_write32 h.w1]
  · rw [Memory.field_frame h.w3 si,Memory.read32_write32 h.w2]
theorem products_execution {s b p a c d l j k z m0 m1 m2 m3}
    (h : Chain s b p a c d l j k z m0 m1 m2 m3) :
    ∃ f, runFuel 11 s = .ok {s with fpu := f, memory := m3, eip := 0x46a820} ∧
      Config f p ∧ f.st 7 = none ∧ f.control = s.fpu.control ∧
      m3.read32 (dx.eval s) = some j ∧ m3.read32 (dy.eval s) = some k ∧
      m3.read32 (dz.eval s) = some z := by
  obtain ⟨f,_,r,post⟩ := products_stable h
  exact ⟨f,r,post⟩

def massField := field .esi 0x158
def massBytes : List Word8 := [0xd9,0x86,0x58,1,0,0]
theorem massSlice : impulse.take 10 = massBytes ++ [0xd9,0xe8,0xde,0xf1] := rfl

structure Entry (s : State) (mass : Word32) (p : Nat) : Prop where
  ip : s.eip = 0x46a7e9
  cfg : Config s.fpu p
  free : s.fpu.st 7 = none
  free2 : s.fpu.st 6 = none
  normal : Normal32 mass
  read : s.memory.read32 (massField.eval s) = some mass
  load : BytesAt s.memory 0x46a7e9 massBytes
  one : BytesAt s.memory 0x46a7ef [0xd9,0xe8]

theorem start_stable {s mass p a c d l j k z m0 m1 m2 m3}
    (e : Entry s mass p) (h : Inputs s (decoded32 mass) p a c d l j k z m0 m1 m2 m3) :
    ∃ g, Stable 2 s {s with fpu := g,eip := 0x46a7f1} ∧ runFuel 2 s = .ok {s with fpu := g, eip := 0x46a7f1} ∧
      Chain {s with fpu := g, eip := 0x46a7f1} (decoded32 mass) p a c d l j k z m0 m1 m2 m3 := by
  have cert : FetchCertificate [] massBytes ⟨.fp (.load massField),6⟩ :=
    .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.last rfl)))))
  have one : FetchCertificate [] [0xd9,0xe8] ⟨.fp (.constant true),2⟩ := .more rfl (.last rfl)
  obtain ⟨f,r,cf,zf,tf,wf,fr⟩ := loadStep (a := massField) (n := 6) e.cfg (freeSlot e.free)
    (by rw [e.ip]; exact cert.fetch_ok e.load (by decide)) e.read e.normal
  let t : State := {s with fpu := f,eip := 0x46a7ef}
  unfold X87.next at r
  rw [e.ip] at r
  change tick s = .ok t at r
  have emp := freeSlot (f := f) (show f.st 7 = none from
    ((pushed cf wf tf zf fr).rest 6 (by decide)).trans e.free2)
  let v : Extended := ⟨false,16383,0x8000000000000000⟩
  obtain ⟨g,hg⟩ : ∃ g, push f v = .ok g := by simp only [push,emp]; exact ⟨_,rfl⟩
  have he : executeFP t (.constant true) = .ok {t with fpu := g} := by
    change push t.fpu ⟨false,16383,0x8000000000000000⟩ = .ok g at hg
    have no := (show Ready t.fpu from cf.ready).2
    simp only [executeFP,no,Bool.false_eq_true,if_false,if_true,hg,Bind.bind,Except.bind,
      Except.mapError,Pure.pure,Except.pure]
  have cg : Config g p := by
    simp only [push,emp] at hg
    cases hg
    exact ⟨cf.ready,cf.pc,cf.rc⟩
  obtain ⟨u,i,w,bfr⟩ := push_spec hg
  have second := ((pushed cg w i u bfr).rest 0 (by decide)).trans zf
  have unit : finite v = .ok numerator := by
    rw [finite_normal v (by unfold v; decide) (by unfold v; decide) (by unfold v; decide)]
    unfold v numerator
    apply congrArg Except.ok
    simp only [Dyadic.mk.injEq]
    decide
  have st := (Stable.one (s := s) (.load massField) (n := 6)
    (by rw [e.ip]; exact cert.fetch_ok e.load (by decide)) r).1
  have snd := one.fetch_ok e.one (by decide)
  have rr := fpTick (s := t) snd he
  refine ⟨g,st.join (Stable.one (.const true) snd rr).1,?_,⟨?_,rfl,cg,v,loaded32 mass,u,second,unit,(normal_load e.normal).2⟩⟩
  · exact advance r (advance rr rfl)
  · cases h; constructor <;> assumption

theorem start {s mass p a c d l j k z m0 m1 m2 m3}
    (e : Entry s mass p) (h : Inputs s (decoded32 mass) p a c d l j k z m0 m1 m2 m3) :
    ∃ g, runFuel 2 s = .ok {s with fpu := g, eip := 0x46a7f1} ∧
      Chain {s with fpu := g, eip := 0x46a7f1} (decoded32 mass) p a c d l j k z m0 m1 m2 m3 := by
  obtain ⟨g,_,r,post⟩ := start_stable e h
  exact ⟨g,r,post⟩

structure Finish (s : State) (m : Memory) (x y j k : Word32) (p : Nat) : Prop where
  c0 : BytesAt m 0x46a820 i0
  c1 : BytesAt m 0x46a824 i1
  c2 : BytesAt m 0x46a82a i2
  c3 : CodeAt m 0x46a830 i3 (vx.eval s)
  c4 : CodeAt m 0x46a836 i4 (vx.eval s)
  c5 : CodeAt m 0x46a83a i5 (vx.eval s)
  rx : m.read32 (vx.eval s) = some x
  ry : m.read32 (vy.eval s) = some y
  sep : Separate (vx.eval s) (dy.eval s)
  nx : Normal32 x
  ny : Normal32 y
  nj : Normal32 j
  nk : Normal32 k
  ax : Range (opD .add j x) p
  ay : Range (opD .add y k) p

theorem prepared {s mass p a c d l j k z m0 m1 m2 m3 x y}
    (e : Entry s mass p) (h : Inputs s (decoded32 mass) p a c d l j k z m0 m1 m2 m3)
    (w : Finish s m3 x y j k p) :
    ∃ f, runFuel 13 s = .ok {s with fpu := f, memory := m3, eip := 0x46a820} ∧
      Impulse {s with fpu := f, memory := m3, eip := 0x46a820} x y j k p ∧
      m3.read32 (dz.eval s) = some z := by
  obtain ⟨g,r,cg⟩ := start e h
  obtain ⟨f,rr,cf,free,_,rj,rk,rz⟩ := products_execution cg
  exact ⟨f,joinRun r rr,⟨rfl,cf,freeSlot free,w.c0,w.c1,w.c2,w.c3,w.c4,w.c5,
    w.rx,w.ry,rj,rk,w.sep,w.nx,w.ny,w.nj,w.nk,w.ax,w.ay⟩,rz⟩

/-- All 19 ticks, including both velocity stores, respect arbitrary
    schedules for the six integer flags. -/
theorem impulse_stable {s mass p a c d l j k z m0 m1 m2 m3 x y}
    (e : Entry s mass p) (h : Inputs s (decoded32 mass) p a c d l j k z m0 m1 m2 m3)
    (w : Finish s m3 x y j k p) {t} (run : runFuel 19 s = .ok t) :
    Stable 19 s t := by
  obtain ⟨g,sa,ra,ch⟩ := start_stable e h
  obtain ⟨f,sb,rb,cfg,free,_,rj,rk,_⟩ := products_stable ch
  have data : Impulse {s with fpu := f,memory := m3,eip := 0x46a820} x y j k p :=
    ⟨rfl,cfg,freeSlot free,w.c0,w.c1,w.c2,w.c3,w.c4,w.c5,w.rx,w.ry,rj,rk,w.sep,w.nx,w.ny,w.nj,w.nk,w.ax,w.ay⟩
  obtain ⟨u,sc,rc,_⟩ := linear_stable data
  have eq := (joinRun (joinRun ra rb) rc).symm.trans run
  cases eq
  exact (sa.join sb).join sc

#print axioms impulse_stable
#print axioms prepared
end Ax86.CaseStudies.Bully.Velocity

namespace Ax86.CaseStudies.Bully.Velocity
open VC X87
def writes (s : State) : Region := fun q =>
  word (scale.eval s) q ∨ word (dx.eval s) q ∨ word (dy.eval s) q ∨
  word (dz.eval s) q ∨ word (vx.eval s) q ∨ word (vy.eval s) q

theorem impulse_frame {s mass p a c d l j k z m0 m1 m2 m3 x y}
    (e : Entry s mass p) (h : Inputs s (decoded32 mass) p a c d l j k z m0 m1 m2 m3)
    (w : Finish s m3 x y j k p) {t} (run : runFuel 19 s = .ok t) :
    t.regs = s.regs ∧ Frame (writes s) s.memory t.memory := by
  obtain ⟨f,r,i,_⟩ := prepared e h w
  obtain ⟨u,r',post,_⟩ := linear_impulse_execution i
  have eq := (joinRun r r').symm.trans run
  cases eq
  refine ⟨post.regs,?_⟩
  intro q out
  simp only [writes,not_or] at out
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := out
  have e1 : t.memory q = m3 q := post.frame q (Classical.byContradiction a4) (Classical.byContradiction a5)
  rw [e1,Frame.store h.w3 q a3,Frame.store h.w2 q a2,Frame.store h.w1 q a1,Frame.store h.w0 q a0]
end Ax86.CaseStudies.Bully.Velocity
