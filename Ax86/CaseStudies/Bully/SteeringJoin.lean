import Ax86.CaseStudies.Bully.SteeringDomain

namespace Ax86.CaseStudies.Bully.Steering.TailData
open X87

def start (back : Bool) : Address := if back then 0x6139ab else 0x613948
def loadBytes : List Word8 := [0xdb,0x44,0x24,0x20]
def jumpBytes : List Word8 := [0xeb,0x61]
theorem suffix_bytes :
    forward.drop 38 = loadBytes ++ jumpBytes ∧ backward.drop 38 = loadBytes := ⟨rfl,rfl⟩

private def loadPacket : Packet := ⟨.fp (.loadInt (stackAddr 0x20)),4⟩
private theorem loadCert : FetchCertificate [] loadBytes loadPacket :=
  .more rfl (.more rfl (.more rfl (.last rfl)))
private theorem jumpCert : FetchCertificate [] jumpBytes ⟨.jump 0x61,2⟩ :=
  .more rfl (.last rfl)

structure BeforeLoad (u : TailData) (s : State) (back : Bool) (bits : Word32) : Prop where
  ip : s.eip = start back
  load : BytesAt s.memory (start back) loadBytes
  jump : back = false → BytesAt s.memory 0x61394c jumpBytes
  code : BytesAt s.memory joinPC common
  ready : Ready s.fpu
  free : s.fpu.slots (s.fpu.status.top-1) = none
  signWord : s.memory.read32 (s.regs.read .esp+0x20) = some bits
  sign : u.sign = fromInt32 bits
  adj : s.memory.read32 (s.regs.read .esp+0x24) = some u.adj
  lateral : s.memory.read32 (s.regs.read .esp+0x7c) = some u.lat
  separated : ∀ i, i < common.length →
    Memory.Away32 (s.regs.read .esp+0x7c) (joinPC + BitVec.ofNat 32 i)
  pc : precision s.fpu.control = some u.p
  rc : rounding s.fpu.control = .nearestEven

def steps (back : Bool) : Nat := if back then 1 else 2

def Loaded (s r : State) : Prop :=
  r.regs = s.regs ∧ r.memory = s.memory ∧ r.flags = s.flags ∧
  r.fpu.control = s.fpu.control ∧ r.fpu.status.top = s.fpu.status.top-1 ∧
  ∀ i : Index, i ≠ 7 → r.fpu.st (1+i) = s.fpu.st i

theorem load_join (u : TailData) (s : State) (back : Bool) (bits : Word32)
    (h : u.BeforeLoad s back bits) :
    ∃ r, runFuel (steps back) s = .ok r ∧ Loaded s r ∧ u.Entry r := by
  obtain ⟨f,hf⟩ : ∃ f, push s.fpu (fromInt32 bits) = .ok f := by
    simp only [push,h.free]
    exact ⟨_,rfl⟩
  obtain ⟨hst,htop,hcw,hframe⟩ := push_spec hf
  let r : State := {s with fpu := f, eip := joinPC}
  let t : State := {s with fpu := f, eip := start back + 4}
  have ht : tick s = .ok t := by
    apply tick_dispatch (p := loadPacket)
    · rw [h.ip]
      exact loadCert.fetch_ok h.load (by decide)
    · have he : executeFP s (.loadInt (stackAddr 0x20)) = .ok {s with fpu := f} := by
        simp only [executeFP,h.ready.2,Bool.false_eq_true,if_false,stackAddr_eval,
          h.signWord,hf,Except.mapError,Bind.bind,Except.bind,Pure.pure,Except.pure]
      simp only [loadPacket,dispatch,he,h.ip]
      rfl
  have hr : Ready f := by
    simp only [push,h.free] at hf
    cases hf
    exact h.ready
  refine ⟨r,?_,⟨rfl,rfl,rfl,hcw,htop,?_⟩,rfl,h.code,hr,?_,h.adj,h.lateral,
    h.separated,?_,?_⟩
  · cases back
    · have hj : tick t = .ok r := by
        apply tick_dispatch (p := ⟨.jump 0x61,2⟩)
        · exact jumpCert.fetch_ok (h.jump rfl) (by decide)
        · rfl
      simp only [steps,Bool.false_eq_true,if_false,runFuel,ht,hj]
    · simp only [steps,if_true,runFuel,ht]
      rfl
  · intro i hi
    change f.st (1+i) = _
    unfold Stack.st
    rw [htop,show s.fpu.status.top-1+(1+i) = s.fpu.status.top+i by bv_decide]
    apply hframe
    rw [htop]
    intro e
    apply hi
    bv_decide
  · rw [h.sign]; exact hst
  · change precision f.control = _
    rw [hcw,h.pc]
  · change rounding f.control = _
    rw [hcw,h.rc]

theorem joined_execution (u : TailData) (s : State) (back : Bool) (bits : Word32)
    (h : u.BeforeLoad s back bits) (d : u.Domain) :
    ∃ r t w, runFuel (steps back + 4) s = .ok t ∧ Loaded s r ∧
      CommonPostcondition r t w ∧ t.fpu.status.top = s.fpu.status.top ∧
      (∀ i : Index, i ≠ 7 → t.fpu.st i = s.fpu.st i) ∧
      binary32 w = .finite ⟨u.sum.neg,u.store.significand,u.store.unbiased-23⟩ := by
  obtain ⟨r,hr,hl,he⟩ := load_join u s back bits h
  obtain ⟨t,w,ht,hp,hw⟩ := execution u r he d
  refine ⟨r,t,w,by rw [runFuel_append,hr]; exact ht,hl,hp,?_,?_,hw⟩
  · rw [hp.2.2.2.2.1,hl.2.2.2.2.1]
    bv_decide
  · intro i hi
    exact (hp.2.2.2.2.2.1 i hi).trans (hl.2.2.2.2.2 i hi)

#print axioms joined_execution
end Ax86.CaseStudies.Bully.Steering.TailData
