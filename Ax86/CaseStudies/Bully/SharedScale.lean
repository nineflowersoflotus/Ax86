import Ax86.CaseStudies.Bully.ImpulseChain
namespace Ax86.CaseStudies.Bully.Velocity
open X87

def ax0 := field .eax 0
def ax4 := field .eax 4
def ax8 := field .eax 8
def sh0 : List Word8 := [0xd9,0x0]
theorem sh0cert : FetchCertificate [] sh0 ⟨.fp (.load ax0),2⟩ :=
  .more rfl (.last rfl)
def sh1 : List Word8 := [0xd9,0x44,0x24,0x4]
theorem sh1cert : FetchCertificate [] sh1 ⟨.fp (.load dx),4⟩ :=
  .more rfl (.more rfl (.more rfl (.last rfl)))
def sh2 : List Word8 := [0xd9,0xc0]
theorem sh2cert : FetchCertificate [] sh2 ⟨.fp (.dup 0),2⟩ :=
  .more rfl (.last rfl)
def sh3 : List Word8 := [0xde,0xca]
theorem sh3cert : FetchCertificate [] sh3 ⟨.fp (.reg .mul 2 true),2⟩ :=
  .more rfl (.last rfl)
def sh4 : List Word8 := [0xd9,0xc9]
theorem sh4cert : FetchCertificate [] sh4 ⟨.fp (.exchange 1),2⟩ :=
  .more rfl (.last rfl)
def sh5 : List Word8 := [0xd9,0x18]
theorem sh5cert : FetchCertificate [] sh5 ⟨.fp (.store ax0 true),2⟩ :=
  .more rfl (.last rfl)
def sh6 : List Word8 := [0xd9,0x40,0x4]
theorem sh6cert : FetchCertificate [] sh6 ⟨.fp (.load ax4),3⟩ :=
  .more rfl (.more rfl (.last rfl))
def sh7 : List Word8 := [0xd8,0xc9]
theorem sh7cert : FetchCertificate [] sh7 ⟨.fp (.reg .mul 1 false),2⟩ :=
  .more rfl (.last rfl)
def sh8 : List Word8 := [0xd9,0x58,0x4]
theorem sh8cert : FetchCertificate [] sh8 ⟨.fp (.store ax4 true),3⟩ :=
  .more rfl (.more rfl (.last rfl))
def sh9 : List Word8 := [0xd8,0x48,0x8]
theorem sh9cert : FetchCertificate [] sh9 ⟨.fp (.mem .mul ax8),3⟩ :=
  .more rfl (.more rfl (.last rfl))
def sh10 : List Word8 := [0xd9,0x58,0x8]
theorem sh10cert : FetchCertificate [] sh10 ⟨.fp (.store ax8 true),3⟩ :=
  .more rfl (.more rfl (.last rfl))
theorem shslice : (shared.drop 2).take 28 = sh0 ++ sh1 ++ sh2 ++ sh3 ++ sh4 ++ sh5 ++ sh6 ++ sh7 ++ sh8 ++ sh9 ++ sh10 := rfl
theorem shared_edges : shared.take 2 = [0x8b,0xc1] ∧ shared.drop 30 = [0xc2,4,0] := ⟨rfl,rfl⟩

structure ScaleBody (s : State) (x y z l u v w : Word32) (p : Nat) (m n o : Memory) : Prop where
  ip : s.eip = 0x88a482
  cfg : Config s.fpu p
  free : s.fpu.slots (s.fpu.status.top-1) = none
  free2 : s.fpu.st 6 = none
  free3 : s.fpu.st 5 = none
  rx : s.memory.read32 (ax0.eval s) = some x
  ry : s.memory.read32 (ax4.eval s) = some y
  rz : s.memory.read32 (ax8.eval s) = some z
  rl : s.memory.read32 (dx.eval s) = some l
  px : Product x l u p
  py : Product y l v p
  pz : Product l z w p
  wx : s.memory.write32 (ax0.eval s) u = some m
  wy : m.write32 (ax4.eval s) v = some n
  wz : n.write32 (ax8.eval s) w = some o
  c0 : BytesAt s.memory 0x88a482 sh0
  c1 : BytesAt s.memory 0x88a484 sh1
  c2 : BytesAt s.memory 0x88a488 sh2
  c3 : BytesAt s.memory 0x88a48a sh3
  c4 : BytesAt s.memory 0x88a48c sh4
  c5 : BytesAt s.memory 0x88a48e sh5
  c6 : BytesAt m 0x88a490 sh6
  c7 : BytesAt m 0x88a493 sh7
  c8 : BytesAt m 0x88a495 sh8
  c9 : BytesAt n 0x88a498 sh9
  c10 : BytesAt n 0x88a49b sh10

theorem vectorFields (s : State) :
    Separate (ax0.eval s) (ax4.eval s) ∧ Separate (ax0.eval s) (ax8.eval s) ∧
    Separate (ax4.eval s) (ax8.eval s) ∧ Separate (ax4.eval s) (ax0.eval s) ∧
    Separate (ax8.eval s) (ax0.eval s) ∧ Separate (ax8.eval s) (ax4.eval s) := by
  simp [Separate,Memory.Away32,ax0,ax4,ax8,field,EffectiveAddress.eval]
  <;> bv_decide (config := { enums := false })

set_option maxHeartbeats 1500000
theorem scale_body {s x y z l u v w p m n o} (h : ScaleBody s x y z l u v w p m n o) :
    ∃ f, runFuel 11 s = .ok {s with fpu := f,memory := o,eip := 0x88a49e} ∧
      f.status.top = s.fpu.status.top ∧ f.control = s.fpu.control ∧
      o.read32 (ax0.eval s) = some u ∧ o.read32 (ax4.eval s) = some v ∧
      o.read32 (ax8.eval s) = some w := by
  obtain ⟨f1,r1,c1,z1,t1,w1,fr1⟩ := loadStep (a := ax0) (n := 2) h.cfg h.free
    (by rw [h.ip]; exact sh0cert.fetch_ok h.c0 (by decide)) h.rx h.px.left
  let s1 : State := {s with fpu := f1,eip := 0x88a484}
  unfold X87.next at r1
  rw [h.ip] at r1
  change tick s = .ok s1 at r1
  have a1 := pushed c1 w1 t1 z1 fr1
  have free : f1.slots (f1.status.top-1) = none := by
    rw [show f1.status.top-1 = f1.status.top+(1+6) by bv_decide (config := { enums := false })]
    exact (a1.rest 6 (by decide)).trans h.free2
  obtain ⟨f2,r2,c2,z2,t2,w2,fr2⟩ := loadStep (s := s1) (a := dx) c1 free
    (sh1cert.fetch_ok h.c1 (by decide)) h.rl h.px.right
  let s2 := next s1 f2 4
  have a2 := pushed c2 w2 t2 z2 fr2
  have free' : f2.st 7 = none :=
    (a2.rest 6 (by decide)).trans ((a1.rest 5 (by decide)).trans h.free3)
  obtain ⟨f3,r3,a3⟩ := dupStep (s := s2) c2 free' z2 (sh2cert.fetch_ok h.c2 (by decide))
  let s3 := next s2 f3 2
  have two : f3.st 2 = some (loaded32 x) :=
    (a3.rest 1 (by decide)).trans ((a2.rest 0 (by decide)).trans z1)

  obtain ⟨ext,hv,hfin⟩ := extended_normal h.px.range.ext
  obtain ⟨f4,r4,c4,w4,t4,z4,o4⟩ := mulPop (s := s3) a3.cfg two a3.zero
    (normal_load h.px.left).2 (normal_load h.px.right).2 (sh3cert.fetch_ok h.c3 (by decide)) hv
  let s4 := next s3 f4 2
  have zz : f4.st 0 = some (loaded32 l) := z4.trans ((a3.rest 0 (by decide)).trans z2)
  obtain ⟨f5,r5,c5,w5,t5,z5,o5⟩ := exchangeStep (s := s4) c4 zz o4
    (sh4cert.fetch_ok h.c4 (by decide))
  let s5 := next s4 f5 2

  obtain ⟨f6,r6,c6,w6,t6,e6,b6,_⟩ := storePop (s := s5) c5 z5 hfin h.px.pack
    (sh5cert.fetch_ok h.c5 (by decide)) h.wx
  let s6 : State := {s with fpu := f6,memory := m,eip := 0x88a490}
  have z6 : f6.st 0 = some (loaded32 l) := b6.trans o5
  obtain ⟨xy,xz,yz,yx,zx,zy⟩ := vectorFields s
  have ry := (Memory.field_frame h.wx xy).trans h.ry
  have rz := (Memory.field_frame h.wy yz).trans ((Memory.field_frame h.wx xz).trans h.rz)
  obtain ⟨f7,r7,c7,z7,t7,w7,fr7⟩ := loadStep (s := s6) c6 (freeSlot e6)
    (sh6cert.fetch_ok h.c6 (by decide)) ry h.py.left
  let s7 := next s6 f7 3
  have one : f7.st 1 = some (loaded32 l) :=
    ((pushed c7 w7 t7 z7 fr7).rest 0 (by decide)).trans z6
  obtain ⟨f8,r8,c8,w8,t8,_,b8⟩ := mulStore (s := s7) (n := 2) c7 z7 h.py
    (.inr ⟨one,sh7cert.fetch_ok h.c7 (by decide)⟩) (sh8cert.fetch_ok h.c8 (by decide)) h.wy
  let s8 : State := {s with fpu := f8,memory := n,eip := 0x88a498}
  obtain ⟨f9,r9,_,w9,t9,_,_⟩ := mulStore (s := s8) (n := 3) c8 (b8.trans one) h.pz
    (.inl ⟨ax8,rz,sh9cert.fetch_ok h.c9 (by decide)⟩) (sh10cert.fetch_ok h.c10 (by decide)) h.wz
  refine ⟨f9,?_,?_,w9.trans (w8.trans (w7.trans (w6.trans (w5.trans (w4.trans
    (a3.cw.trans (w2.trans w1))))))),?_,?_,Memory.read32_write32 h.wz⟩
  · exact advance r1 (advance r2 (advance r3 (advance r4 (advance r5 (advance r6
      (advance r7 (joinRun r8 r9)))))))
  · have t3 := a3.top
    change f2.status.top = f1.status.top-1 at t2
    change f3.status.top = f2.status.top-1 at t3
    change f4.status.top = f3.status.top+1 at t4
    change f5.status.top = f4.status.top at t5
    change f6.status.top = f5.status.top+1 at t6
    change f7.status.top = f6.status.top-1 at t7
    change f8.status.top = f7.status.top+1 at t8
    change f9.status.top = f8.status.top+1 at t9
    rw [t9,t8,t7,t6,t5,t4,t3,t2,t1]
    bv_decide (config := { enums := false })
  · rw [Memory.field_frame h.wz zx,Memory.field_frame h.wy yx,Memory.read32_write32 h.wx]
  · rw [Memory.field_frame h.wz zy,Memory.read32_write32 h.wy]

def helperEntry (s : State) : State :=
  {s.setReg .eax (s.regs.read .ecx) with eip := 0x88a482}

theorem shared_execution {s : State} {x y z l u v w p m n o target}
    (ip : s.eip = 0x88a480) (mov : BytesAt s.memory 0x88a480 [0x8b,0xc1])
    (h : ScaleBody (helperEntry s) x y z l u v w p m n o)
    (ret : BytesAt o 0x88a49e [0xc2,4,0]) (stack : o.read32 (s.regs.read .esp) = some target) :
    ∃ f, runFuel 13 s = .ok { (helperEntry s).setReg .esp (s.regs.read .esp+8) with
      fpu := f, memory := o, eip := target } ∧ f.status.top = s.fpu.status.top ∧
      f.control = s.fpu.control ∧ o.read32 (s.regs.read .ecx) = some u ∧
      o.read32 (s.regs.read .ecx+4) = some v ∧ o.read32 (s.regs.read .ecx+8) = some w := by
  have cm : FetchCertificate [] [0x8b,0xc1]
      ⟨.linear (.register ⟨.movReg .eax .ecx,2⟩),2⟩ := .more rfl (.last rfl)
  have cr : FetchCertificate [] [0xc2,4,0] ⟨.ret 4,3⟩ := .more rfl (.more rfl (.last rfl))
  have r : tick s = .ok (helperEntry s) := by
    apply tick_dispatch (show fetch s.memory s.eip = _ by rw [ip]; exact cm.fetch_ok mov (by decide))
    simp [dispatch,execute,ip,helperEntry]
  obtain ⟨f,run,tf,cw,rx,ry,rz⟩ := scale_body h
  let t : State := {helperEntry s with fpu := f,memory := o,eip := 0x88a49e}
  have last : tick t = .ok { (helperEntry s).setReg .esp (s.regs.read .esp+8) with
      fpu := f, memory := o, eip := target } := by
    apply tick_dispatch (cr.fetch_ok ret (by decide))
    have hs : t.memory.read32 (t.regs.read .esp) = some target := stack
    simp only [dispatch,hs]
    have eq : t.regs.read .esp + 4 + (4 : Word16).zeroExtend 32 = s.regs.read .esp+8 := by
      change s.regs.read .esp + 4 + _ = _
      bv_decide (config := { enums := false })
    rw [eq]
    rfl
  refine ⟨f,advance r (joinRun run (advance (n := 0) last rfl)),tf,cw,?_⟩
  simpa [helperEntry,State.setReg,ax0,ax4,ax8,field,EffectiveAddress.eval,
    Registers.read,Registers.write] using And.intro rx (And.intro ry rz)
#print axioms shared_execution
end Ax86.CaseStudies.Bully.Velocity
