import Ax86.CaseStudies.Bully.ImpulseChain
namespace Ax86.CaseStudies.Bully.Velocity.Power
open X87

/-- True selects the inline block, false the call of the shared helper. -/
def pc (b : Bool) : Address := if b then 0x614fa4 else 0x614f54
def literal (b : Bool) : Address := if b then 0x900d40 else 0x8ffcf8
def bits (b : Bool) : BitVec 64 := if b then 0x3fee666660000000 else 0x3fefae1480000000
def mant (b : Bool) : Nat := if b then 0xf333330000000000 else 0xfd70a40000000000
def base (b : Bool) : Dyadic := ⟨false,mant b,-64⟩
def coeff (b : Bool) : Extended := ⟨false,16382,BitVec.ofNat 64 (mant b)⟩
def code (b : Bool) := if b then inlineScale else scaleCall
def ea (b : Bool) : EffectiveAddress := { displacement := literal b }
def timeField : EffectiveAddress := { displacement := 0xc1a9a4 }
def disp (b : Bool) : Word32 := if b then 0x247bbb else 0x247c0b

theorem widened (b : Bool) :
    widen64 (bits b) = .ok (coeff b) ∧ finite (coeff b) = .ok (base b) := by
  have chk : (widen64 (bits b)).toOption = some (coeff b) ∧
      (finite (coeff b)).toOption = some (base b) := by cases b <;> decide
  constructor
  · have h := chk.1
    cases e : widen64 (bits b) <;> simp [e,Except.toOption] at h ⊢
    exact h
  · have h := chk.2
    cases e : finite (coeff b) <;> simp [e,Except.toOption] at h ⊢
    exact h

structure Call (b : Bool) (s : State) (dt : Word32) (p : Nat) (m : Memory) : Prop where
  ip : s.eip = pc b
  cfg : Config s.fpu p
  free : s.fpu.st 7 = none
  free2 : s.fpu.st 6 = none
  load : BytesAt s.memory (pc b) ((code b).take 6)
  time : BytesAt s.memory (pc b+6) (((code b).drop 6).take 6)
  call : BytesAt s.memory (pc b+12) (((code b).drop 12).take 5)
  constRead : s.memory.read64 (literal b) = some (bits b)
  dtRead : s.memory.read32 0xc1a9a4 = some dt
  normal : Normal32 dt
  save : s.memory.write32 (s.regs.read .esp-4) (pc b+17) = some m

theorem c0 (b : Bool) : FetchCertificate [] ((code b).take 6) ⟨.fp (.loadDouble (ea b)),6⟩ := by
    cases b <;> exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.last rfl)))))
theorem c1 (b : Bool) : FetchCertificate [] (((code b).drop 6).take 6) ⟨.fp (.load timeField),6⟩ := by
    cases b <;> exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.last rfl)))))
theorem c2 (b : Bool) : FetchCertificate [] (((code b).drop 12).take 5) ⟨.call (disp b),5⟩ := by
    cases b <;> exact .more rfl (.more rfl (.more rfl (.more rfl (.last rfl))))

theorem off (b : Bool) : pc b+6+BitVec.ofNat 32 6 = pc b+12 := by cases b <;> rfl
theorem off2 (b : Bool) : pc b+12+BitVec.ofNat 32 5 = pc b+17 := by cases b <;> rfl
theorem target (b : Bool) : pc b+17+disp b = 0x85cb70 := by cases b <;> rfl

theorem firstLoad {b s dt p m} (h : Call b s dt p m) :
    ∃ f, tick s = .ok {s with fpu := f,eip := pc b+6} ∧ Config f p ∧
      f.st 0 = some (coeff b) ∧ f.st 7 = none := by
  have emp := freeSlot h.free
  obtain ⟨f,hf⟩ : ∃ f, push s.fpu (coeff b) = .ok f := by simp only [push,emp]; exact ⟨_,rfl⟩
  have read : readDouble s (ea b) = .ok (coeff b) := by
    have addr : (ea b).eval s = literal b := by simp [ea,EffectiveAddress.eval]
    simp only [readDouble,addr,h.constRead,(widened b).1]
  have he : executeFP s (.loadDouble (ea b)) = .ok {s with fpu := f} := by
    simp only [executeFP,h.cfg.ready.2,Bool.false_eq_true,if_false,read,hf,Bind.bind,
      Except.bind,Except.mapError,Pure.pure,Except.pure]
  have fetch0 : fetch s.memory s.eip = .ok ⟨.fp (.loadDouble (ea b)),6⟩ := by
    rw [h.ip]; exact (c0 b).fetch_ok h.load (by simp only [List.length_take]; omega)
  have r := fpTick fetch0 he
  rw [h.ip] at r
  let t : State := {s with fpu := f,eip := pc b+6}
  change tick s = .ok t at r
  have cf : Config f p := by
    simp only [push,emp] at hf
    cases hf
    exact ⟨h.cfg.ready,h.cfg.pc,h.cfg.rc⟩
  obtain ⟨zf,tf,wf,fr⟩ := push_spec hf
  have free : f.st 7 = none := ((pushed cf wf tf zf fr).rest 6 (by decide)).trans h.free2
  exact ⟨f,r,cf,zf,free⟩

theorem power_call_memory {b s dt p m} (h : Call b s dt p m) :
    ∃ t, runFuel 3 s = .ok t ∧ t.eip = 0x85cb70 ∧
      t.fpu.st 0 = some (loaded32 dt) ∧ t.fpu.st 1 = some (coeff b) ∧
      t.memory.read32 (t.regs.read .esp) = some (pc b+17) ∧ t.memory = m := by
  obtain ⟨f,r,cf,zf,free⟩ := firstLoad h
  let t : State := {s with fpu := f,eip := pc b+6}
  have hr : t.memory.read32 (timeField.eval t) = some dt := by
    rw [show timeField.eval t = 0xc1a9a4 by simp [timeField,EffectiveAddress.eval]]
    exact h.dtRead
  obtain ⟨g,rg,cg,zg,tg,wg,fg⟩ := loadStep (s := t) cf (freeSlot free)
    ((c1 b).fetch_ok h.time (by simp only [List.length_take]; omega)) hr h.normal
  let u : State := {s with fpu := g,eip := pc b+12}
  have ip2 : t.eip + BitVec.ofNat 32 6 = pc b+12 := off b
  unfold X87.next at rg
  rw [ip2] at rg
  change tick t = .ok u at rg
  let v : State := {u.setReg .esp (s.regs.read .esp-4) with memory := m,eip := 0x85cb70}
  have rv : tick u = .ok v := by
    apply tick_dispatch ((c2 b).fetch_ok h.call (by simp only [List.length_take]; omega))
    have i : u.eip + BitVec.ofNat 32 5 = pc b+17 := off2 b
    have j : pc b+17+disp b = 0x85cb70 := target b
    have save : u.memory.write32 (u.regs.read .esp-4) (pc b+17) = some m := h.save
    simp only [dispatch,i,save,j]; rfl
  refine ⟨v,advance r (advance rg (advance (n := 0) rv rfl)),rfl,zg,
    ((pushed cg wg tg zg fg).rest 0 (by decide)).trans zf,?_,rfl⟩
  simp only [v,State.setReg,read_write_same]
  exact Memory.read32_write32 h.save

theorem power_call {b s dt p m} (h : Call b s dt p m) :
    ∃ t, runFuel 3 s = .ok t ∧ t.eip = 0x85cb70 ∧
      t.fpu.st 0 = some (loaded32 dt) ∧ t.fpu.st 1 = some (coeff b) ∧
      t.memory.read32 (t.regs.read .esp) = some (pc b+17) := by
  obtain ⟨t,r,i,a,c,d,_⟩ := power_call_memory h
  exact ⟨t,r,i,a,c,d⟩

theorem returnSlice : (inlineScale.drop 17).take 12 = q0 ++ q1 ++ q0 := rfl

structure Returned (s : State) (d : Dyadic) (l : Word32) (p : Nat) (m n : Memory) : Prop where
  ip : s.eip = 0x614fb5
  cfg : Config s.fpu p
  result : ∃ v, s.fpu.st 0 = some v ∧ finite v = .ok d
  wide : 2^63 ≤ d.mant
  normal : Normal32 l
  range : SingleRange d (quantize d 24 .nearestEven)
  pack : asSingle d (quantize d 24 .nearestEven) = .ok l
  repack : asSingle (decoded32 l) (quantize (decoded32 l) 24 .nearestEven) = .ok l
  first : s.memory.write32 (scale.eval s) l = some m
  second : m.write32 (scale.eval s) l = some n
  c0 : BytesAt s.memory 0x614fb5 q0
  c1 : BytesAt m 0x614fb9 q1
  c2 : BytesAt m 0x614fbd q0

theorem power_store {s d l p m n} (h : Returned s d l p m n) :
    ∃ f, runFuel 3 s = .ok {s with fpu := f,memory := n,eip := 0x614fc1} ∧
      Config f p ∧ f.st 7 = none ∧ n.read32 (scale.eval s) = some l := by
  obtain ⟨v,top,fin⟩ := h.result
  obtain ⟨a,ra,ca,_,_,free,_⟩ := storePop (s := s) (dst := scale) (k := 4) h.cfg top fin h.pack
    (by rw [h.ip]; exact q0cert.fetch_ok h.c0 (by decide)) h.first
  unfold X87.next at ra
  rw [h.ip] at ra
  let t : State := {s with fpu := a,memory := m,eip := 0x614fb9}
  obtain ⟨b,rb,cb,zb,_⟩ := loadStep (s := t) ca (freeSlot free)
    (q1cert.fetch_ok h.c1 (by decide)) (Memory.read32_write32 h.first) h.normal
  obtain ⟨f,rf,cf,_,_,ef,_⟩ := storePop (s := next t b 4) cb zb (normal_load h.normal).2
    h.repack (q0cert.fetch_ok h.c2 (by decide)) h.second
  exact ⟨f,advance ra (advance rb (advance (n := 0) rf rfl)),cf,ef,Memory.read32_write32 h.second⟩
#print axioms power_call
#print axioms power_store
end Ax86.CaseStudies.Bully.Velocity.Power
