import Ax86.Verification.Structured
import Ax86.Verification.EncodingSequence
namespace Ax86.Examples.CallPair
open VC
def bytes : List Word8 := [0x8d,0x41,1,0xc3,0xe8,0xf7,0xff,0xff,0xff,0x40,0xc3]
def lea : Site := ⟨0x1000,[0x8d,0x41,1],⟨.lea .eax {base := some .ecx,displacement := 1},3⟩,
  by ax86_decode,by decide⟩
def returnAt (pc : Address) : Site :=
  ⟨pc,[0xc3],⟨.ret 0,1⟩,by ax86_decode,by decide⟩
def caller : Site := ⟨0x1004,[0xe8,0xf7,0xff,0xff,0xff],⟨.call 0xfffffff7,5⟩,
  by ax86_decode,by decide⟩
def inc : Site := ⟨0x1009,[0x40],⟨.linear (.register ⟨.unary .inc .eax,1⟩),1⟩,
  by ax86_decode,by decide⟩
def plusOne := Plan.line lea (.line (returnAt 0x1003) .done)
def sp (s : State) := s.regs.read .esp
def arg (s : State) := s.regs.read .ecx

/-- The callee is independent of its caller and return address. -/
theorem callee {s : State} {pc : Address} (ip : s.eip = 0x1000)
    (image : BytesAt s.memory 0x1000 [0x8d,0x41,1,0xc3])
    (stack : s.memory.read32 (sp s) = some pc) (Q : State → Prop)
    (k : ∀ t : State, t.eip = pc → t.memory = s.memory → t.fpu = s.fpu →
      t.regs = (s.regs.write .eax (arg s + 1)).write .esp (sp s+4) → Q t) :
    generate plusOne Q s := by
  obtain ⟨a,b,c,d,_⟩ := image
  refine node (i := lea) ⟨ip,a,b,c,trivial⟩ ?_
  intro v
  refine ⟨_,rfl,?_⟩
  refine VC.ret (i := returnAt 0x1003) (n := 1) (k := 0) (pc := pc) rfl ⟨?_,d,trivial⟩ ?_ ?_
  · change s.eip + 3 = _
    rw [ip]; rfl
  · exact stack
  intro w
  refine k _ rfl rfl rfl ?_
  simp [prepare,State.setReg,EffectiveAddress.eval,lea,Registers.read,Registers.write,arg,sp]

structure Pre (s : State) (target : Word32) : Prop where
  ip : s.eip = 0x1004
  image : BytesAt s.memory 0x1000 bytes
  stack : s.memory.read32 (sp s) = some target
  scratch : ∃ old, s.memory.read32 (sp s - 4) = some old
  sep : Outside (word (sp s - 4)) 0x1000 11

structure Post (s : State) (target : Word32) (t : State) : Prop where
  ip : t.eip = target
  result : t.regs.read .eax = arg s + 2
  abi : cdeclGPR s t
  fp : t.fpu = s.fpu
  frame : Frame (word (sp s - 4)) s.memory t.memory

def plan := Plan.line caller (plusOne.append (.line inc (.line (returnAt 0x100a) .done)))

theorem encoding : EncodedSequence bytes
    [lea.packet,(returnAt 0x1003).packet,caller.packet,inc.packet,(returnAt 0x100a).packet] :=
  .integer (.leaECX 1) (.integer .ret (.integer (.nearCall 0xf7 255 255 255)
    (.integer .incEAX (.integer .ret .nil))))

theorem summaryOne {s : State} {pc : Address} (ip : s.eip = 0x1000)
    (image : BytesAt s.memory 0x1000 [0x8d,0x41,1,0xc3])
    (stack : s.memory.read32 (sp s) = some pc) :
    generate plusOne (fun t => t.eip = pc ∧ t.memory = s.memory ∧ t.fpu = s.fpu ∧
      t.regs = (s.regs.write .eax (arg s + 1)).write .esp (sp s+4)) s :=
  callee ip image stack _ (fun _ a b c d => ⟨a,b,c,d⟩)

theorem obligations {s target} (h : Pre s target) : generate plan (Post s target) s := by
  obtain ⟨_,mapped⟩ := h.scratch
  obtain ⟨m,hw⟩ := Memory.write32_exists mapped 0x1009
  have frame := Frame.store hw
  have image := frame.code h.image h.sep
  obtain ⟨a,b,c,d,_,_,_,_,_,e,f,_⟩ := image
  obtain ⟨_,_,_,_,i,j,k,l,o,_⟩ := h.image
  have stack := (frame.read (a := sp s) (by ax86_separate)).trans h.stack
  refine VC.call (i := caller) (n := 5) (d := 0xfffffff7) (m := m)
    rfl ⟨h.ip,i,j,k,l,o,trivial⟩ ?_ ?_
  · rw [advanceIP,h.ip]; exact hw
  intro u
  refine VC.chain (summaryOne (pc := 0x1009) ?_ ⟨a,b,c,d,trivial⟩ (Memory.read32_write32 hw)) ?_
  · rw [advanceIP,h.ip]; change (0x1004 : Word32) + 5 + 0xfffffff7 = 0x1000; decide
  rintro t ⟨ip,mem,fp,regs⟩
  change t.memory = m at mem
  have restore : sp t = sp s := by
    simp [sp,regs,State.setReg,prepare]; bv_decide (config := { enums := false })
  have r : t.regs.read .eax = arg s + 1 := by
    simp [arg,regs,State.setReg,prepare,Registers.read,Registers.write]
  rw [← mem] at e f stack
  refine node (i := inc) ⟨ip,e,trivial⟩ ?_
  intro v
  refine ⟨_,rfl,?_⟩
  refine VC.ret (i := returnAt 0x100a) (n := 1) (k := 0) (pc := target)
    rfl ⟨?_,f,trivial⟩ ?_ ?_
  · change t.eip + 1 = _
    rw [ip]; rfl
  · rw [← restore] at stack; exact stack
  intro w
  refine ⟨rfl,?_,⟨?_,?_⟩,fp,by rw [← mem] at frame; exact frame⟩
  · change t.regs.read .eax + 1 = _
    rw [r,BitVec.add_assoc]; rfl
  · change sp t + 4 + (0 : Word16).zeroExtend 32 = _
    rw [restore]; simp [sp]
  · intro reg hr
    cases reg <;> simp [execute,evalUnary,inc,State.setReg,Registers.read,Registers.write,prepare,regs] at *
theorem plus_two {s target} (h : Pre s target) : Total (Post s target) s :=
  sound (obligations h)

#print axioms plus_two
end Ax86.Examples.CallPair
