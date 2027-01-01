import Ax86.CaseStudies.Bully.SteeringBytes
import Ax86.Verification.Contracts

namespace Ax86.CaseStudies.Bully.Steering
open X87

/-- The branch-specific entry is after the external axis-read call.
    The fixed stack is disjoint from code and constant data. The model starts
    with exactly one live x87 operand (the second read of axis 17). -/
def sp : Address := 0x100000
def tmp : Address := sp + 0x24
def lateral : Address := sp + 0x7c

def overlay (m : Memory) (a : Address) (bs : List Word8) : Memory :=
  fun p => (bs[(p-a).toNat]?).orElse (fun _ => m p)

def image : Memory :=
  overlay (overlay (overlay (overlay (overlay (fun _ => none)
    forwardEntry forward) backwardEntry backward) joinPC common)
    0x900d50 forwardCoeff) 0x9316f8 backwardCoeff

def signedBytes (negative : Bool) : List Word8 :=
  if negative then [255,255,255,255] else [1,0,0,0]

def lateralBytes (negative large : Bool) : List Word8 :=
  [0,0,(if large then 0 else 0x80), (if negative then 0xbe + (if large then 1 else 0) else 0x3e + (if large then 1 else 0))]

def input (back negative large : Bool) : State :=
  { State.initial with
    eip := if back then backwardEntry else forwardEntry
    regs := fun r => if r = .esp then sp else 0
    fpu := { slots := fun i => if i = 0 then some ⟨back,16382,0x8000000000000000⟩ else none }
    memory := overlay (overlay (overlay image (sp+0x20) (signedBytes negative))
      tmp [0,0,0,0x3f]) lateral (lateralBytes negative large) }

def fuel (back : Bool) : Nat := if back then 16 else 17

def unsignedResult (back large : Bool) : Word32 :=
  if back then (if large then 0x40080000 else 0x3ff00000)
  else (if large then 0x3f266666 else 0x3ecccccd)

def resultBits (back negative large : Bool) : Word32 :=
  unsignedResult back large ||| (if negative then 0x80000000 else 0)

def post (back negative large : Bool) (t : State) : Prop :=
  t.eip = exitPC ∧ t.regs.read .esp = sp+16 ∧
  t.fpu.status.top = 1 ∧ t.fpu.st 0 = none ∧
  t.fpu.control = 0x37f ∧ t.memory.read32 lateral = some (resultBits back negative large)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

/-- The two branches and common continuation run from the actual listing bytes.
    Quantified over both lateral signs and two exactly representable magnitudes. -/
theorem steering_machine_correctness (back negative large : Bool) :
    ∃ t, runFuel (fuel back) (input back negative large) = .ok t ∧
      post back negative large t := by
  cases back <;> cases negative <;> cases large <;>
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem steering_contract (back negative large : Bool) :
    SafeSteps (fun s => s = input back negative large) (fuel back)
      (post back negative large) := by
  rintro s rfl
  exact steering_machine_correctness back negative large

end Ax86.CaseStudies.Bully.Steering
