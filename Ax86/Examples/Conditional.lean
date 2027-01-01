import Ax86.Verification.Rules
import Ax86.Verification.EncodingSequence

namespace Ax86.Examples.Conditional
open VC

def bytes : List Word8 := [0x85,0xd2,0x74,2,0x89,0x11,0xc3]
def test : Site := ⟨0x1000,[0x85,0xd2],⟨.linear (.register ⟨.alu .test .edx (.reg .edx),2⟩),2⟩,
  by ax86_decode,by decide⟩
def je : Site := ⟨0x1002,[0x74,2],⟨.branch 4 2,2⟩,by ax86_decode,by decide⟩
def mov : Site := ⟨0x1004,[0x89,0x11],⟨.linear (.memory (.store {base := some .ecx} .edx) 2),2⟩,
  by ax86_decode,by decide⟩
def leaveSite : Site := ⟨0x1006,[0xc3],⟨.ret 0,1⟩,by ax86_decode,by decide⟩

theorem encoding : EncodedSequence bytes [test.packet,je.packet,mov.packet,leaveSite.packet] :=
  .integer .testEDX (.integer (.jz 2) (.integer .storeEDX (.integer .ret .nil)))

def graph : Graph := fun pc =>
  [test,je,mov,leaveSite].find? (fun i => i.pc == pc)

def path (b : Bool) : Plan :=
  if b then .line leaveSite .done else .line mov (.line leaveSite .done)

theorem discovery : unfoldCFG graph 4 0x1000 = .line test (.node je path) := by
  have h : (fun b => unfoldCFG graph 2 (if b then 0x1006 else 0x1004)) = path := by
    funext b; cases b <;> rfl
  exact congrArg (fun k => Plan.line test (.node je k)) h

def ptr (s : State) := s.regs.read .ecx
def value (s : State) := s.regs.read .edx
def sp (s : State) := s.regs.read .esp

structure Pre (s : State) (target : Address) : Prop where
  entry : s.eip = 0x1000
  image : BytesAt s.memory 0x1000 bytes
  stack : s.memory.read32 (sp s) = some target
  writable : value s ≠ 0 → ∃ old, s.memory.read32 (ptr s) = some old
  stackSep : value s ≠ 0 → ∀ p, word (sp s) p → ¬ word (ptr s) p
  codeSep : value s ≠ 0 → Memory.Away32 (ptr s) 0x1006

structure Post (s : State) (target : Address) (t : State) : Prop where
  returned : t.eip = target
  regs : t.regs = s.regs.write .esp (sp s + 4)
  fp : t.fpu = s.fpu
  stack : t.memory.read32 (sp s) = some target
  zero : value s = 0 → t.memory = s.memory
  write : value s ≠ 0 → t.memory.read32 (ptr s) = some (value s)
  frame : Frame (word (ptr s)) s.memory t.memory

theorem obligations {s target} (h : Pre s target) :
    generate (unfoldCFG graph 4 0x1000) (Post s target) s := by
  rw [discovery]
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,_⟩ := h.image
  refine testSelf (i := test) (r := .edx) (n := 2) (k := 2) rfl ⟨h.entry,b0,b1,trivial⟩ ?_
  have ip : advanceIP s 2 = 0x1002 := by rw [advanceIP,h.entry]; rfl
  rw [ip]
  refine branch (i := je) (cc := 4) (d := 2) (n := 2) rfl ⟨rfl,b2,b3,trivial⟩ (zero_flag (value s)) ?_
  intro c
  by_cases hz : value s = 0
  · rw [beq_iff_eq.mpr hz]
    refine VC.ret (i := leaveSite) (k := 0) (n := 1) rfl ⟨rfl,b6,trivial⟩ h.stack ?_
    intro c'
    exact ⟨rfl,by simp [prepare,State.setReg,sp],rfl,h.stack,fun _ => rfl,
      fun ne => False.elim (ne hz),fun _ _ => rfl⟩
  · rw [beq_eq_false_iff_ne.mpr hz]
    obtain ⟨_,mapped⟩ := h.writable hz
    obtain ⟨m,hw⟩ := Memory.write32_exists mapped (value s)
    have frame := Frame.store hw
    have stack := (frame.read (h.stackSep hz)).trans h.stack
    have code : m 0x1006 = some 0xc3 :=
      (frame _ (fun contra => contra (h.codeSep hz))).trans b6
    refine VC.store (i := mov) (m := m) (a := {base := some .ecx}) (r := .edx) (n := 2) (k := 2)
      rfl ⟨rfl,b4,b5,trivial⟩ ?_ ?_
    · change s.memory.write32 (EffectiveAddress.eval {base := some .ecx} s) (value s) = some m
      simpa [EffectiveAddress.eval,ptr] using hw
    intro c'
    refine VC.ret (i := leaveSite) (k := 0) (n := 1) rfl ⟨rfl,code,trivial⟩ stack ?_
    intro c''
    exact ⟨rfl,by simp [prepare,State.setReg,sp],rfl,stack,fun e => False.elim (hz e),
      fun _ => Memory.read32_write32 hw,frame⟩

theorem save_correct {s target} (h : Pre s target) :
    Total (Post s target) s := sound (obligations h)

theorem binary_correct {s target} (h : Pre s target) :
    ∃ n t, runFuel n s = .ok t ∧ Post s target t := (save_correct h).run

#print axioms encoding
#print axioms binary_correct
end Ax86.Examples.Conditional
