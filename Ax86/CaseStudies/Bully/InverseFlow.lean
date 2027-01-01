import Ax86.Verification.Structured
import Ax86.Verification.EncodingSequence
import Ax86.CaseStudies.Bully.ImpulseChain

namespace Ax86.CaseStudies.Bully.Velocity.InverseFlow
open X87 VC

def divide : Site := ⟨0x46a7f1,[0xde,0xf1],⟨.fp (.divReg 1 true true),2⟩,by ax86_decode,by decide⟩
def spill : Site := ⟨0x46a7f3,q0,⟨.fp (.store scale true),4⟩,q0cert,by decide⟩
def reload : Site := ⟨0x46a7f7,q1,⟨.fp (.load scale),4⟩,q1cert,by decide⟩
def plan := Plan.line divide (.line spill (.line reload .done))

theorem encoding : EncodedSequence ((impulse.drop 8).take 10)
    [divide.packet,spill.packet,reload.packet] :=
  .integer .divPop (.floating (.storeESP 16) (.floating (.loadESP 16) .nil))

structure Post (s : State) (b : Dyadic) (p : Nat) (t : State) : Prop where
  ip : t.eip = 0x46a7fb
  regs : t.regs = s.regs
  control : t.fpu.control = s.fpu.control
  cfg : Config t.fpu p
  frame : Frame (word (scale.eval s)) s.memory t.memory
  result : ∃ w, asSingle (inverseD b p) (quantize (inverseD b p) 24 .nearestEven) = .ok w ∧
    t.memory.read32 (scale.eval s) = some w ∧ t.fpu.st 0 = some (loaded32 w)

/-- Local assumptions only. The later component multiplications, velocity
    writes and even the other scratch slots are irrelevant here. -/
structure Pre (s : State) (b : Dyadic) (p : Nat) (l : Word32) (m : Memory) : Prop where
  ip : s.eip = 0x46a7f1
  cfg : Config s.fpu p
  operands : ∃ u v, s.fpu.st 0 = some u ∧ s.fpu.st 1 = some v ∧
    finite u = .ok numerator ∧ finite v = .ok b
  pos : b.neg = false
  nz : b.mant ≠ 0
  ext : ExtendedRange numerator (divideQ numerator b p .nearestEven) p
  lo : -16382 < (divideQ numerator b p .nearestEven).unbiased
  pack : asSingle (inverseD b p) (quantize (inverseD b p) 24 .nearestEven) = .ok l
  normal : Normal32 l
  w0 : s.memory.write32 (scale.eval s) l = some m
  divCode : BytesAt s.memory 0x46a7f1 [0xde,0xf1]
  c0 : BytesAt s.memory 0x46a7f3 q0
  c1 : BytesAt m 0x46a7f7 q1

set_option maxHeartbeats 1000000
theorem obligations {s b p l m0} (h : Pre s b p l m0) :
    generate plan (Post s b p) s := by
  obtain ⟨u,v,one,mass,hu,hv⟩ := h.operands
  refine retire (i := divide) ⟨h.ip,h.divCode⟩ ?_
  intro choice
  obtain ⟨t,r,rt,ip,mem,regs,_,top,fin,cfg,_,cw,_⟩ :=
    reciprocal_state (s := prepare s choice) h.ip h.divCode h.cfg one mass hu hv h.pos h.nz h.ext h.lo
  refine ⟨t,rt,?_⟩
  have mem' : t.memory = s.memory := mem
  have regs' : t.regs = s.regs := regs
  have addr : scale.eval t = scale.eval s := by simp [EffectiveAddress.eval,regs']
  have code : BytesAt t.memory 0x46a7f3 q0 := mem'.symm ▸ h.c0
  refine retire (i := spill) ⟨ip,code⟩ ?_
  intro a1
  have hw : t.memory.write32 (scale.eval t) l = some m0 := by rw [mem',addr]; exact h.w0
  obtain ⟨f,r1,c1,w1,_,empty,_,_⟩ := storePop (s := prepare t a1) (dst := scale) (k := 4)
    cfg top fin h.pack (by change fetch t.memory t.eip = _; rw [ip]; exact q0cert.fetch_ok code (by decide)) hw
  let v1 : State := {next (prepare t a1) f 4 with memory := m0}
  have pc : v1.eip = 0x46a7f7 := by change t.eip + 4 = _; rw [ip]; rfl
  refine ⟨v1,r1,retire (i := reload) ⟨pc,h.c1⟩ ?_⟩
  intro a2
  obtain ⟨g,r2,c2,z2,_,w2,_⟩ := loadStep (s := prepare v1 a2) (a := scale) (n := 4)
    c1 (freeSlot empty) (by change fetch m0 v1.eip = _; rw [pc]; exact q1cert.fetch_ok h.c1 (by decide))
    (Memory.read32_write32 hw) h.normal
  refine ⟨_,r2,?_⟩
  change Post s b p (next (prepare v1 a2) g 4)
  refine ⟨?_,regs',w2.trans (w1.trans cw),c2,Frame.store h.w0, l,h.pack,Memory.read32_write32 h.w0,z2⟩
  change v1.eip + 4 = _
  rw [pc]; rfl

theorem verified {s b p l m} (h : Pre s b p l m) :
    Total (Post s b p) s := sound (obligations h)
#print axioms verified
end Ax86.CaseStudies.Bully.Velocity.InverseFlow

namespace Ax86.CaseStudies.Bully.Velocity.InverseFlow
open X87 VC

theorem scheduled {s b p a c d l j k z m0 m1 m2 m3}
    (h : Chain s b p a c d l j k z m0 m1 m2 m3) (pick : Schedule) :
    ∃ t, replay pick 3 s = .ok t ∧ Post s b p t := by
  have localPre : Pre s b p l m0 :=
    ⟨h.ip,h.cfg,h.operands,h.pos,h.nz,h.ext,h.lo,h.pack,h.x.left,h.w0,h.divCode,h.c0,h.c1⟩
  obtain ⟨sites,t,path,post⟩ := coverage (obligations localPre) pick
  refine ⟨t,?_,post⟩
  have len : sites.length = 3 := by
    cases path with
    | step _ _ _ h1 =>
      cases h1 with
      | step _ _ _ h2 =>
        cases h2 with
        | step _ _ _ h3 => cases h3; rfl
  exact len ▸ path.retires

#print axioms scheduled
end Ax86.CaseStudies.Bully.Velocity.InverseFlow
