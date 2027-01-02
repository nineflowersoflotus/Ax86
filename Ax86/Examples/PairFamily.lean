import Ax86.Verification.WordIR
import Ax86.Verification.Descending
import Ax86.Examples.CallPair

namespace Ax86.Examples.PairFamily
open VC CallPair

structure Input (sites : List Site) (entry target : Address) (s : State) : Prop where
  ip : s.eip = entry
  image : Descending.Code sites s (word (sp s - 4))
  stack : s.memory.read32 (sp s) = some target
  scratch : ∃ old, s.memory.read32 (sp s - 4) = some old

/-- Reuse a summary by matching its entry, bytes and return continuation.
    The caller may be moved and its arithmetic re-encoded. -/
theorem verify {sites entry target s} (h : Input sites entry target s)
    (callSite first last bump exitSite : Site)
    (hc : callSite ∈ sites) (hf : first ∈ sites) (hl : last ∈ sites)
    (hb : bump ∈ sites) (he : exitSite ∈ sites)
    (delta : Word32) (n : Nat) (op : Delta)
    (pc : entry = callSite.pc) (dest : entry + 5 + delta = 0x1000)
    (callOK : callSite.packet = ⟨.call delta,5⟩)
    (firstOK : first = lea) (lastOK : last = returnAt 0x1003)
    (cont : entry + 5 = bump.pc)
    (bumpOK : bump.packet = ⟨.linear (.register ⟨op.instr .eax,n⟩),n⟩)
    (normalized : op.term .eax = .add (.reg .eax) (.lit 1))
    (finishPC : entry + 5 + BitVec.ofNat 32 n = exitSite.pc)
    (finishOK : exitSite.packet = ⟨.ret 0,1⟩) :
    Total (Post s target) s := by
  subst first last
  obtain ⟨_,mapped⟩ := h.scratch
  obtain ⟨m,hw⟩ := Memory.write32_exists mapped (entry+5)
  have frame := Frame.store hw
  have code (i) (hi : i ∈ sites) := frame.code (h.image.loaded i hi) (h.image.apart i hi)
  have stack := (frame.read (a := sp s) (by ax86_separate)).trans h.stack
  obtain ⟨a,b,c,_⟩ := code lea hf
  have retcode := code _ hl
  apply sound (p := .line callSite (plusOne.append (.line bump (.line exitSite .done))))
  refine VC.call callOK ⟨h.ip.trans pc,h.image.loaded _ hc⟩ (m := m) ?_ ?_
  · rw [advanceIP,h.ip]; exact hw
  intro u
  refine VC.chain (summaryOne (pc := entry+5) ?_ ⟨a,b,c,retcode⟩ (Memory.read32_write32 hw)) ?_
  · rw [advanceIP,h.ip]; exact dest
  rintro t ⟨ip,mem,fp,regs⟩
  change t.memory = m at mem
  have restore : sp t = sp s := by
    simp [sp,regs,State.setReg,prepare]; bv_decide (config := { enums := false })
  have r : t.regs .eax = arg s + 1 := by
    simp [arg,regs,State.setReg,prepare,Registers.read,Registers.write]
  have b1 := code _ hb
  have b2 := code _ he
  rw [← mem] at b1 b2 stack
  refine node (i := bump) ⟨ip.trans cont,b1⟩ ?_
  intro v
  rw [bumpOK]
  refine ⟨_,Delta.exactStep _ _ _ _,?_⟩
  rw [Term.lower_ok,normalized]
  refine VC.ret (i := exitSite) (pc := target) finishOK ⟨?_,b2⟩ ?_ ?_
  · change t.eip + BitVec.ofNat 32 n = _
    rw [ip]; exact finishPC
  · rw [← restore] at stack; exact stack
  intro w
  refine ⟨rfl,?_,⟨?_,?_⟩,fp,by rw [← mem] at frame; exact frame⟩
  · change t.regs .eax + 1 = _
    rw [r,BitVec.add_assoc]; rfl
  · change sp t + 4 + (0 : Word16).zeroExtend 32 = _
    rw [restore]; simp [sp]
  · intro reg hr
    cases reg <;> simp [State.setReg,Registers.read,Registers.write,prepare,regs] at hr ⊢

#print axioms verify
end Ax86.Examples.PairFamily
