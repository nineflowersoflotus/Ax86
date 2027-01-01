import Ax86.CaseStudies.Bully.SteeringExecution

namespace Ax86.CaseStudies.Bully.Steering
open X87

/-- The first axis-17 read has returned just before this block. The second
    stack argument is still present; ADD ESP,8 precedes the lateral compare.
    FCOM compares zero against y. FNSTSW captures that result before FCOMP
    compares zero against x; TEST AH,5 therefore tests the first comparison. -/
def selectEntry : Address := 0x6138d5
def selectForward : Address := 0x6138eb
def selectBackward : Address := 0x61394e
def selectCode : List Word8 :=
  [0xd9,0xee,                      -- FLDZ
   0xd8,0xd1,                      -- FCOM ST(1)
   0x83,0xc4,8,                    -- ADD ESP,8
   0xdf,0xe0,                      -- FNSTSW AX
   0xdd,0xd9,                      -- FSTP ST(1)
   0xd8,0x5c,0x24,0x6c,            -- FCOMP m32real
   0xf6,0xc4,5,                    -- TEST AH,5
   0xdf,0xe0,                      -- FNSTSW AX
   0x7a,0x63]                      -- JP 0061394E

/-- Identical sign-selection bytes at both destinations of JP. -/
def signCode : List Word8 :=
  [0xf6,0xc4,0x41,0x89,0x6c,0x24,0x10,0x74,8,
   0xc7,0x44,0x24,0x10,1,0,0,0]

def selectInput (back negative large : Bool) : State :=
  { input back negative large with
    eip := selectEntry
    regs := fun r => if r = .esp then sp else if r = .ebp then 0xffffffff else 0
    memory := overlay (overlay (overlay (overlay (overlay image selectEntry selectCode)
      selectForward signCode) selectBackward signCode) (sp+0x18) [0,0,0,0])
      (sp+0x74) (lateralBytes negative large) }

def chosen (back negative _large : Bool) (t : State) : Prop :=
  t.eip = (if back then selectBackward else selectForward) ∧
  t.regs.read .esp = sp+8 ∧
  t.flags.pf = some back ∧
  -- C0 in the second FNSTSW is 1 iff 0 < x; C3 is zero for these samples.
  (t.regs.read8 .ah &&& 0x41) = (if negative then 0 else 1) ∧
  t.fpu.status.top = 1 ∧ t.fpu.st 0 = none

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem select_correctness (back negative large : Bool) :
    ∃ t, runFuel 9 (selectInput back negative large) = .ok t ∧ chosen back negative large t := by
  cases back <;> cases negative <;> cases large <;>
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Both sign paths store the multiplier in the local used by the subsequent
    FILD. The external calls between these blocks remain an environment obligation. -/
theorem select_sign_correctness (back negative large : Bool) :
    ∃ t, runFuel (9 + if negative then 3 else 4) (selectInput back negative large) = .ok t ∧
      t.eip = (if back then 0x61395f else 0x6138fc) ∧
      t.memory.read32 (sp+0x18) = some (if negative then 0xffffffff else 1) := by
  cases back <;> cases negative <;> cases large <;> exact ⟨_,rfl,rfl,rfl⟩

#print axioms select_correctness
#print axioms select_sign_correctness
end Ax86.CaseStudies.Bully.Steering
