import Ax86.Verification.Rules
import Ax86.CaseStudies.Bully.SteeringBranch

namespace Ax86.CaseStudies.Bully.SignFlow
open VC Steering

def start (back : Bool) := if back then selectBackward else selectForward
def slot : EffectiveAddress := {base := some .esp,displacement := 16}
def check (b : Bool) : Site :=
  ⟨start b,[0xf6,0xc4,0x41],⟨.linear (.register ⟨.testByteImm .ah 0x41,3⟩),3⟩,
    by ax86_decode,by decide⟩
def save (b : Bool) : Site :=
  ⟨start b+3,[0x89,0x6c,0x24,0x10],⟨.linear (.memory (.store slot .ebp) 4),4⟩,
    by ax86_decode,by decide⟩
def skip (b : Bool) : Site :=
  ⟨start b+7,[0x74,8],⟨.branch 4 8,2⟩,by ax86_decode,by decide⟩
def replace (b : Bool) : Site :=
  ⟨start b+9,[0xc7,0x44,0x24,0x10,1,0,0,0],⟨.linear (.memory (.storeImm slot 1) 8),8⟩,
    by ax86_decode,by decide⟩
def suffixBytes := signCode.drop 7
def flow (b : Bool) : Plan :=
  .line (check b) (.line (save b) (.node (skip b)
    (fun taken => if taken then .done else .line (replace b) .done)))

def zero (s : State) := (s.regs.read8 .ah &&& 0x41).zeroExtend 32 == 0

structure Pre (b : Bool) (s : State) : Prop where
  ip : s.eip = start b
  image : BytesAt s.memory (start b) signCode
  mapped : ∃ old, s.memory.read32 (slot.eval s) = some old
  sep : Outside (word (slot.eval s)) (start b+7) 10

structure Post (b : Bool) (s t : State) : Prop where
  ip : t.eip = start b + 17
  regs : t.regs = s.regs
  fp : t.fpu = s.fpu
  result : t.memory.read32 (slot.eval s) = some (if zero s then s.regs.read .ebp else 1)
  frame : Frame (word (slot.eval s)) s.memory t.memory

theorem obligations {b s} (h : Pre b s) : generate (flow b) (Post b s) s := by
  have layout : BytesAt s.memory (check b).pc (check b).bytes ∧
      BytesAt s.memory (save b).pc (save b).bytes ∧
      BytesAt s.memory (start b+7) suffixBytes := by
    have code := h.image
    cases b <;> obtain ⟨a,c,d,e,f,g,i,j⟩ := code <;>
      exact ⟨⟨a,c,d,trivial⟩,⟨e,f,g,i,trivial⟩,j⟩
  obtain ⟨old,read⟩ := h.mapped
  obtain ⟨m,hw⟩ := Memory.write32_exists read (s.regs.read .ebp)
  have fr := Frame.store hw
  have code := fr.code layout.2.2 h.sep
  obtain ⟨a,c,rest⟩ := code
  have later : BytesAt m (replace b).pc (replace b).bytes := by cases b <;> exact rest
  have j : BytesAt m (skip b).pc (skip b).bytes := ⟨a,c,trivial⟩
  unfold flow
  refine testByte (i := check b) (r := .ah) (v := 0x41) (k := 3) (n := 3)
    rfl ⟨h.ip,layout.1⟩ ?_
  rw [advanceIP,h.ip]
  refine VC.store (i := save b) (a := slot) (r := .ebp) (k := 4) (n := 4)
    rfl ⟨rfl,layout.2.1⟩ hw ?_
  intro u
  have zf : condition (byteLogicFlags (s.regs.read8 .ah &&& 0x41)) 4 = some (zero s) :=
    zero_flag _
  refine branch (i := skip b) (cc := 4) (d := 8) (n := 2) (b := zero s)
    rfl ⟨by cases b <;> rfl,j⟩ (condition_known (s := {s with flags := byteLogicFlags (s.regs.read8 .ah &&& 0x41)}) zf u) ?_
  intro v
  cases hz : zero s with
  | true =>
    change Post _ _ _
    refine ⟨by cases b <;> rfl,rfl,rfl,?_,fr⟩
    rw [hz]; exact Memory.read32_write32 hw
  | false =>
    obtain ⟨n,hw'⟩ := Memory.write32_exists (Memory.read32_write32 hw) 1
    refine storeImm (i := replace b) (a := slot) (v := 1) (n := 8) (k := 8)
      rfl ⟨by cases b <;> rfl,later⟩ hw' ?_
    intro w
    change Post _ _ _
    refine ⟨by cases b <;> rfl,rfl,rfl,?_,?_⟩
    · rw [hz]; exact Memory.read32_write32 hw'
    · intro p hp
      exact (Frame.store hw' p hp).trans (fr p hp)

theorem sign_correct {b s} (h : Pre b s) : Total (Post b s) s :=
  sound (obligations h)
#print axioms sign_correct
end Ax86.CaseStudies.Bully.SignFlow
