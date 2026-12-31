import Ax86.Verification.Contracts

/- Source: nineflowersoflotus/bully-skateboard-physics at
2dbda1f3d3c4ec34c43d9f9ae83ef0750a7e2b717e63fcff4e09e3df95886dfa
assembly/shared_vector_scale.asm, lines 10-12. The listing identifies Bully.exe
SHA256 457b595ae70e92031b04954de36525e52dd9ab5eb5f7364480ad2542e8a7d67b.
This is a transcription, not a direct extraction from the executable.
The test operands are deliberately chosen halfway inputs, not game constants. -/
namespace Ax86.Scale
open X87
def entry : Address := 0x88a490
def code : List Word8 := [0xd9,0x40,4,0xd8,0xc9,0xd9,0x58,4]
def addr : EffectiveAddress := { base := some .eax, displacement := 4 }

theorem decoding :
    decodePacket code = .ok (⟨.fp (.load addr),3⟩,[0xd8,0xc9,0xd9,0x58,4]) ∧
    decodePacket [0xd8,0xc9,0xd9,0x58,4] =
      .ok (⟨.fp (.reg .mul 1 false),2⟩,[0xd9,0x58,4]) ∧
    decodePacket [0xd9,0x58,4] = .ok (⟨.fp (.store addr true),3⟩,[]) :=
  ⟨rfl,rfl,rfl⟩

def scalar : Extended := ⟨false,16383,0x8000010000000000⟩
def initial (cw : Word16) : State :=
  { State.initial with
    regs := fun r => if r = .eax then 0x1000 else 0
    eip := entry
    fpu := { control := cw, slots := fun j => if j = 0 then some scalar else none }
    memory := fun a =>
      if 0x1004 ≤ a.toNat && a.toNat < 0x1008 then
        [0,0,0xc0,0x3f][a.toNat-0x1004]?
      else code[(a-entry).toNat]? }

/-- 1.5 * (1 + 2^-23) is exact in ST(0) and midway between two singles. -/
def product : Extended := ⟨false,16383,0xc000018000000000⟩

def post (word : Word32) (up : Bool) (t : State) : Prop :=
  t.eip = entry+8 ∧ t.regs = (initial 0x37f).regs ∧ t.flags = (initial 0x37f).flags ∧
  t.fpu.status.top = 0 ∧ t.fpu.st 0 = some scalar ∧ t.fpu.st 7 = none ∧
  t.fpu.status.low = 32 ∧ t.fpu.status.c1 = some up ∧
  t.memory.read32 0x1004 = some word

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def result (n : Nat) (cw : Word16) := match runFuel n (initial cw) with
  | .ok s => s
  | .error _ => State.initial

theorem exact_product : ∃ t, runFuel 2 (initial 0x37f) = .ok t ∧
    t.eip = entry + 5 ∧ t.fpu.st 0 = some product ∧ t.fpu.status.low = 0 := by
  exact ⟨result 2 0x37f, rfl, rfl, rfl, rfl⟩

theorem nearest : ∃ t, runFuel 3 (initial 0x37f) = .ok t ∧ post 0x3fc00002 true t := by
  exact ⟨result 3 0x37f, rfl, rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem downward : ∃ t, runFuel 3 (initial 0x77f) = .ok t ∧ post 0x3fc00001 false t := by
  exact ⟨result 3 0x77f, rfl, rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Ax86.Scale

namespace Ax86.Scale
open X87
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

/-- Equality to n * 2^-24 expressed by cross multiplication. -/
def units (v : Value) (n : Nat) : Prop :=
  match v with
  | .finite x => x.neg = false ∧ x.mant * 2^(x.exp+24).toNat = n * 2^(-(x.exp+24)).toNat
  | _ => False

/-- The two rounded results differ from the exact product by +1 and -1
    unit of 2^-24 respectively. The adjacent binary32 spacing here is 2^-23. -/
theorem midpoint :
    units (binary32 0x3fc00000) 25165824 ∧ units scalar.value 16777218 ∧
    25165824 * 16777218 = 25165827 * 2^24 ∧ units product.value 25165827 ∧
    units (binary32 0x3fc00002) (25165827 + 1) ∧
    units (binary32 0x3fc00001) (25165827 - 1) := by
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem frame :
    (initial 0x37f).memory.write32 0x1004 0x3fc00002 = some (result 3 0x37f).memory ∧
    (result 3 0x37f).fpu.control = 0x37f := by
  exact ⟨rfl,rfl⟩

theorem contract : SafeSteps (fun s => s = initial 0x37f) 3
    (fun t => post 0x3fc00002 true t ∧
      ∃ x, t.memory.read32 0x1004 = some x ∧ units (binary32 x) (25165827+1)) := by
  rintro s rfl
  obtain ⟨t,h,p⟩ := nearest
  exact ⟨t,h,p,0x3fc00002,p.2.2.2.2.2.2.2.2,midpoint.2.2.2.2.1⟩
end Ax86.Scale
