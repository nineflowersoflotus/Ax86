import Ax86
open Ax86
example : littleEndian32 0x78 0x56 0x34 0x12 = 0x12345678 := by decide
example : (match decodeOne [0xB8, 10, 0, 0, 0] with
  | .ok (d, []) => (execute d State.initial).regs.read .eax
  | _ => 0) = 10 := by decide
example : (match decodeOne [0xB8, 10] with
  | .error .truncated => true
  | _ => false) = true := by decide
example : (match decodeOne [0xCC] with
  | .error (.unsupported _) => true
  | _ => false) = true := by decide

example : (addFlags 0xffffffff 1).cf = some true := by decide
example : (addFlags 0xffffffff 1).zf = some true := by decide
example : (addFlags 0x7fffffff 1).ofl = some true := by decide
example : (subFlags 0 1).cf = some true := by decide
example : (subFlags 0x80000000 1).ofl = some true := by decide
example : (addFlags 15 1).af = some true := by decide
example : parity8 3 = true := by decide
example : parity8 1 = false := by decide
example : (run [⟨.movImm .eax 10, 5⟩, ⟨.addImm .eax 20, 5⟩]
  State.initial).regs.read .eax = 30 := by decide
example : (match decodeOne [5, 20, 0, 0, 0] with
  | .ok (d, []) => (execute d State.initial).regs.read .eax
  | _ => 0) = 20 := by decide

example : (decodeModRM 0xc1).mode = 3 := by decide
example : (decodeModRM 0xc1).rm = 1 := by decide
example : (match decodeRegisterMov 0x89 0xc1 with
  | some (.movReg .ecx .eax) => true
  | _ => false) = true := by decide
example : (Memory.read32 (fun _ => some 0x12) 0) = some 0x12121212 := by decide
example : (match executeMemory (.push .eax) State.initial with
  | .error (.write _) => true
  | _ => false) = true := by decide
example : (match executeMemory (.pop .esp) { State.initial with memory := fun _ => some 1 } with
  | .ok s => s.regs.read .esp
  | _ => 0) = 0x01010101 := by decide

example : (match decodeOperation [0x50] with
  | .ok (.memory (.push .eax) 1, []) => true
  | _ => false) = true := by decide

example : (match runChecked [.memory (.push .eax) 1, .memory (.pop .ecx) 1]
    { State.initial with
      regs := fun r => if r = .esp then 0x1000 else 42
      memory := fun _ => some 0 } with
  | .ok s => s.regs.read .ecx == 42 && s.regs.read .esp == 0x1000 && s.eip == 2
  | _ => false) = true := by decide

example : (match runChecked [.memory (.push .eax) 1] State.initial with
  | .error (.write _) => true
  | _ => false) = true := by decide

namespace ProgramTests
def start (code : List Word8) (sp : Word32 := 0x1000) : State :=
  { State.initial with
    regs := fun r => if r = .esp then sp else 0
    memory := fun a => if 0xffc ≤ a.toNat && a.toNat < 0x1004 then some 0
      else code[a.toNat]? }

def check (code : List Word8) (n : Nat) (p : State → Bool) : Bool :=
  match runFuel n (start code) with
  | .ok s => p s
  | _ => false

example : check AddReturn.bytes 3 (fun s =>
    s.regs.read .eax == 30 && s.regs.read .esp == 0x1004 && s.eip == 0) := by decide
example : check [0xe8,1,0,0,0,0x90,0xc3] 2 (fun s =>
    s.eip == 5 && s.regs.read .esp == 0x1000 && s.memory.read32 0xffc == some 5) := by decide
example : check [0xc2,8,0] 1 (fun s => s.regs.read .esp == 0x100c) := by decide
example : check [0x83,0xc0,0xff] 1 (fun s =>
    s.regs.read .eax == 0xffffffff && s.flags.sf == some true && s.eip == 3) := by decide
example : check [0x31,0xc0,0x74,0xfc] 2 (fun s =>
    s.eip == 0 && s.flags.af == none && s.flags.pf == some true) := by decide
example : check [0x39,0xc0,0x0f,0x85,1,0,0,0] 2 (fun s => s.eip == 8) := by decide
example : check [0xeb,0xfe] 3 (fun s => s.eip == 0) := by decide
example : check [0xb4,0xaa,0xb0,0xbb] 2 (fun s => s.regs.read .eax == 0xaabb) := by decide
example : check [0x83,0xe8,1,0x40] 2 (fun s =>
    s.flags.cf == some true && s.flags.zf == some true) := by decide
example : check [0x8d,0x44,0x24,0xfc] 1 (fun s =>
    s.regs.read .eax == 0xffc && s.eip == 4) := by decide
example : check [0x41,0x8d,0x04,0x8d,8,0,0,0] 2 (fun s =>
    s.regs.read .eax == 12 && s.eip == 8) := by decide
example : check [0x40,0x89,0x04,0x24,0x8b,0x0c,0x24] 3 (fun s =>
    s.regs.read .ecx == 1 && s.eip == 7) := by decide
example : check [0x89,0xe5,0xc9] 2 (fun s =>
    s.regs.read .ebp == 0 && s.regs.read .esp == 0x1004) := by decide
example : (match tick (start [0x74,1]) with
  | .error (.undefinedCondition _) => true | _ => false) = true := by decide
example : (match tick (start [0x8b,4]) with
  | .error (.fetch 2) => true | _ => false) = true := by decide
example : (match tick (start [0x66]) with
  | .error (.decode (.unsupported _)) => true | _ => false) = true := by decide
example : (match tick (start [0xc3] 0x5000) with
  | .error (.data (.read 0x5000)) => true | _ => false) = true := by decide
end ProgramTests

-- Regression for inverted compound conditions (JA, JGE, JG).
example : [7#4, 13#4, 15#4].map (condition
    { cf := some false, zf := some false, sf := some false, ofl := some false }) =
    [some true, some true, some true] := by decide

example : ProgramTests.check [0x81,0xc0,0,0,0,0x80,0xf7,0xd8] 2
    (fun s => s.flags.ofl == some true && s.flags.cf == some true && s.eip == 8) := by decide
example : ProgramTests.check [0x83,0xc8,1,0xf7,0xd0] 2
    (fun s => s.regs.read .eax == 0xfffffffe && s.flags.sf == some false) := by decide
example : (match tick (ProgramTests.start [0xe8,0,0,0,0] 0x8000) with
  | .error (.data (.write 0x7ffc)) => true | _ => false) = true := by decide

namespace SprintTests
open ProgramTests
-- Unknown inputs cannot block a decision already forced by a known flag.
example : condition { cf := some true } 6 = some true := by decide
example : condition { zf := some true } 7 = some false := by decide
example : condition { zf := some true } 14 = some true := by decide
example : condition { zf := some true } 15 = some false := by decide
example : condition { zf := some false } 14 = none := by decide

example : (match dispatch ⟨.linear (.register ⟨.nop, 7⟩), 1⟩ State.initial with
  | .ok t => t.eip == 1 | _ => false) = true := by decide
example : (match dispatch ⟨.linear (.memory (.push .eax) 7), 1⟩ (start []) with
  | .ok t => t.eip == 1 | _ => false) = true := by decide

def pcAfter (z : Bool) :=
  match chooseTick (start [0x74,0x7f]) ⟨false,false,false,z,false,false⟩ with
  | .ok t => some t.eip
  | _ => none
example : pcAfter true = some 129 ∧ pcAfter false = some 2 := by decide
example : check [0xb4,0x80,0x0f,0xbe,0xcc,0x0f,0xb6,0xd4] 3 (fun s =>
    s.regs.read .ecx == 0xffffff80 && s.regs.read .edx == 128 && s.eip == 8) := by decide
example : check [0xb4,0xff,0x30,0xe0] 2 (fun s =>
    s.regs.read .eax == 0xffff && s.flags.sf == some true && s.flags.af == none) := by decide
example : check [0xb8,0x78,0x56,0x34,0x12,0x32,0xc0,0xc3] 3 (fun s =>
    s.regs.read .eax == 0x12345600 && s.eip == 0 && s.regs.read .esp == 0x1004 &&
    s.flags.pf == some true && s.flags.zf == some true && s.flags.af == none) := by decide

def truncated (bs : List Word8) : Bool :=
  match decodePacket bs with
  | .error .truncated => true
  | _ => false
example : [[0x0f,0xbe], [0x32], [0x8b,0x04,0x25,1,2,3], [0xc2,0], [0x0f,0x85,0]].all
    truncated = true := by decide
example : (match (runTo 8 1 (start [0x8d,0xc0])).reason with
  | .unsupported 0x8d => true | _ => false) = true := by decide
example : (match (runTo 8 1 (start [0x0f,0xb6,0x00])).reason with
  | .unsupported _ => true | _ => false) = true := by decide
example : (match (runTo 1 1 (start [0x90])).reason with
  | .stopped => true | _ => false) = true := by decide
example : (runTo 0 0 State.initial).history.length = 0 := by decide
example : (match runTo 2 4 (start [0xeb,0xfe]) with
  | ⟨xs,_,.exhausted⟩ => xs.length == 4 | _ => false) = true := by decide
example : (match runTo 8 2 (start [0x90,0x32]) with
  | ⟨[_],t,.fault (.fetch 2)⟩ => t.eip == 1 | _ => false) = true := by decide
example : (match (runTo 8 1 (start [0x74,0])).reason with
  | .unresolved 4 => true | _ => false) = true := by decide

open Symbolic
def block : List Line := [⟨.load .eax .esp 0, 3⟩, ⟨.add .eax .ecx, 2⟩, ⟨.cmp .eax .edx, 2⟩]
example : ((compile block).regs .eax).eval (start []) = some 0 := by decide
example : Guard.eval (start []) ⟨(compile block).flags, 4⟩ = some true := by decide
example : ((compile block).regs .eax).eval State.initial = none := by decide
example (s : State) (h : ∃ x, s.memory.read32 (s.regs.read .esp) = some x) :
    Obligations s {} block := by
  unfold block
  ax86_reads
  exact h
end SprintTests

namespace X87Tests
open X87
example : (match fld32 {} 0x3fc00000 with
  | .ok s => s.status.top == 7 && s.status.c1 == some false &&
    s.st 0 == some ⟨false, 16383, 0xc000000000000000⟩
  | _ => false) = true := by decide
example : (match widen 0x80000000 with
  | .ok x => x == ⟨true,0,0⟩ | _ => false) = true := by decide
example : (match widen 1 with | .error .subnormal => true | _ => false) = true := by decide
example : (match widen 0x7f800000 with | .error .special => true | _ => false) = true := by decide
example : (match fld32 { slots := fun _ => some ⟨false,0,0⟩ } 0 with
  | .error .occupiedDestination => true | _ => false) = true := by decide
example : [0x037f,0x077f,0x0b7f,0x0f7f].map rounding =
    [.nearestEven,.down,.up,.towardZero] := by decide
end X87Tests

namespace SprintTests
open ProgramTests Symbolic
/-- MOV EAX,[ESP] / ADD EAX,ECX / CMP EAX,EDX -/
def input : State := start [0x8b,0x04,0x24,0x01,0xc8,0x39,0xd0]

theorem fetched_block : ∃ t, runFuel 3 input = .ok t ∧
    t.regs.read .eax = 0 ∧ condition t.flags 4 = some true ∧ t.eip = 7 := by
  have layout : Layout input.memory input.eip block := ⟨rfl, rfl, rfl, trivial⟩
  have safe : Obligations input {} block := ⟨⟨0,rfl⟩, trivial, trivial, trivial⟩
  obtain ⟨u, hu, model⟩ := bytes_sound input block {} input (initial input) safe layout
  have a : some (0 : Word32) = some (u.regs.read .eax) := model.reg .eax
  have b : some (subFlags 0 0) = some u.flags := model.flags
  refine ⟨u, hu, (Option.some.inj a).symm, ?_, model.ip⟩
  rw [← Option.some.inj b]
  rfl

example (s : State) (h : s.eip = 0) : wpN 0 (fun t => t.eip = 0) s := by
  ax86_wp
  simp [h]

-- The same resolution of ZF must persist across two successive conditional jumps.
example : (match chooseTick (start [0x74,0,0x74,5])
    ⟨false,false,false,true,false,false⟩ with
    | .ok t => match chooseTick t ⟨false,false,false,false,false,false⟩ with
      | .ok u => u.eip == 9
      | _ => false
    | _ => false) = true := by decide
end SprintTests

namespace IntegratedFP
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open X87
example : (Scale.result 3 0xb7f).memory.read32 0x1004 = some 0x3fc00002 := by decide
example : (Scale.result 3 0xf7f).memory.read32 0x1004 = some 0x3fc00001 := by decide
example : (Scale.result 2 0x7f).fpu.status.low = 32 := by decide
example : (Scale.result 2 0x27f).fpu.status.low = 0 := by decide
example : (match runFuel 3 (Scale.initial 0x35f) with
  | .error (.fpUnsupported .unmaskedPrecision) => true | _ => false) = true := by decide
example : (match runFuel 2 (Scale.initial 0x17f) with
  | .error (.fpUnsupported .reservedPC) => true | _ => false) = true := by decide
example : (match tick (ProgramTests.start [0xd9,0xc9]) with
  | .error (.fpUnsupported .empty) => true | _ => false) = true := by decide
example : (match tick (ProgramTests.start [0xd9,0x44,0x24]) with
  | .error (.fetch 3) => true | _ => false) = true := by decide
example : (match decodePacket [0xd9,0xf1] with
  | .error (.unsupported _) => true | _ => false) = true := by decide
example : tagWord {} = 65535 := by decide
example : tagWord (Scale.initial 0x37f).fpu = 65532 := by decide
example : binary32 1 = .finite ⟨false,1,-149⟩ := by decide
example : binary64 1 = .finite ⟨false,1,-1074⟩ := by decide
example : binary64 0xfff0000000000000 = .infinity true := by decide
example : binary32 0x7fc00001 = .nan false true 0x400001 := by decide
example : Extended.value ⟨false,1,1⟩ = .unsupported := by decide
example : (match asSingle ⟨false,1,-130⟩ (quantize ⟨false,1,-130⟩ 24 .nearestEven) with
  | .error .tiny => true | _ => false) = true := by decide
example : (match asSingle ⟨false,1,128⟩ (quantize ⟨false,1,128⟩ 24 .down) with
  | .error .overflow => true | _ => false) = true := by decide
def fpCheck (bs : List Word8) (n : Nat) (p : Stack → Bool) : Bool :=
  match runFuel n { Scale.initial 0x37f with eip := 0, memory := fun a => bs[a.toNat]? } with
  | .ok t => p t.fpu
  | _ => false
example : fpCheck [0xd9,0xc0,0xd9,0xe0,0xd9,0xc9] 3 (fun f =>
    f.st 0 == some Scale.scalar && f.st 1 == some { Scale.scalar with sign := true }) := by decide
example : fpCheck [0xd9,0xe0,0xd9,0xe1] 2 (fun f => f.st 0 == some Scale.scalar) := by decide
example : fpCheck [0xd9,0xc0,0xde,0xe9] 2 (fun f =>
    f.st 0 == some ⟨false,0,0⟩ && f.status.top == 0) := by decide
end IntegratedFP

namespace FPWordTests
open X87
example : (match runFuel 2 { Scale.initial 0x37f with
                              eip := 0
                              memory := (ProgramTests.start [0xd8,0xd0,0xdf,0xe0]).memory } with
  | .ok t => t.regs.read .eax == 0x4000
  | _ => false) = true := by decide
example : (match tick (ProgramTests.start [0xdf,0xe0]) with
  | .error (.fpUnsupported .unknownStatus) => true | _ => false) = true := by decide
example : (match runFuel 2 (ProgramTests.start [0xd9,0x3c,0x24,0xd9,0x2c,0x24]) with
  | .ok t => t.memory.read32 0x1000 == some 0x37f && t.fpu.control == 0x37f
  | _ => false) = true := by decide
example : IntegratedFP.fpCheck [0xd9,0xc0,0xd8,0xd9] 2 (fun f =>
    f.status.c3 == some true && f.status.top == 0) := by decide
end FPWordTests

namespace SteeringInstructionTests
open X87
example : (fromInt32 0x80000000).value = .finite ⟨true,2^63,-32⟩ := by decide
example : fromInt32 0 = ⟨false,0,0⟩ := by decide
example : fromInt32 0xffffffff = ⟨true,16383,0x8000000000000000⟩ := by decide
example : (match widen64 0x8000000000000000 with
  | .ok x => x = ⟨true,0,0⟩ | _ => False) := by rfl
example : (match widen64 1 with
  | .error .subnormal => true | _ => false) = true := by decide
example : (match widen64 0x7ff8000000000000 with
  | .error .special => true | _ => false) = true := by decide
example : (match decodePacket [0xdc,0x0d,0,0,0] with
  | .error .truncated => true | _ => false) = true := by decide
example : (match decodePacket [0xd9,0xe9] with
  | .error (.unsupported _) => true | _ => false) = true := by decide
example : (match decodePacket [0xf6,0xcc,5] with
  | .error (.unsupported _) => true | _ => false) = true := by decide
example : (match decodePacket [0xc7,0x44,0x24,0x10,1,0,0] with
  | .error .truncated => true | _ => false) = true := by decide
example : (match decodePacket [0xc7,0x4c,0x24,0x10,1,0,0,0] with
  | .error (.unsupported _) => true | _ => false) = true := by decide
example : (match tick (ProgramTests.start [0xdd,0xd9]) with
  | .error (.fpUnsupported .empty) => true | _ => false) = true := by decide
example : (match tick (ProgramTests.start [0xdd,0x05,0,0,0x90,0]) with
  | .error (.data (.read 0x900000)) => true | _ => false) = true := by decide
end SteeringInstructionTests

namespace GeneralRoundingTests
open X87
-- Normal-store rounding: both tie parities, carry, both signs, and every RC.
def packed (m : Nat) (neg : Bool) (rc : Rounding) : Except Limit Word32 :=
  let d : Dyadic := ⟨neg,m,-24⟩
  asSingle d (quantize d 24 rc)
example : (packed 16777217 false .nearestEven).toOption = some 0x3f800000 := by decide
example : (packed 16777219 false .nearestEven).toOption = some 0x3f800002 := by decide
example : (packed 33554431 false .nearestEven).toOption = some 0x40000000 := by decide
example : (packed 16777217 false .up).toOption = some 0x3f800001 := by decide
example : (packed 16777217 true .down).toOption = some 0xbf800001 := by decide
example : (packed 16777217 true .towardZero).toOption = some 0xbf800000 := by decide
example : (packed 16777217 false .down).toOption = some 0x3f800000 := by decide
end GeneralRoundingTests

namespace SymbolicTailTests
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
open X87 Ax86.CaseStudies.Bully.Steering
def tailInput : State :=
  { State.initial with
    eip := joinPC
    regs := fun r => if r = .esp then 0x200000 else 0xabcdef01
    memory := overlay (overlay (overlay (overlay (fun _ => none) joinPC common)
      0x200024 [0,0,0,0x3f]) 0x20007c [0,0,0x80,0x3e]) 0x200080 [0x5a]
    fpu := { status := {top := 7}, slots := fun i =>
      if i = 7 then some ⟨false,16383,0x8000000000000000⟩
      else if i = 0 then some ⟨true,16383,0x8000000000000000⟩ else none } }
-- TOP wraps from 7 to 0, the next live register becomes ST(0),
-- and the adjacent byte beyond the 4-byte store is untouched.
example : (match runFuel 4 tailInput with
  | .ok t => t.eip == exitPC && t.regs.read .esp == 0x200010 &&
      t.regs.read .eax == 0xabcdef01 && t.fpu.status.top == 0 &&
      t.fpu.st 0 == some ⟨true,16383,0x8000000000000000⟩ &&
      t.fpu.st 7 == none && t.memory.read32 0x20007c == some 0x3f400000 &&
      t.memory 0x200080 == some 0x5a
  | .error _ => false) = true := by decide
end SymbolicTailTests

namespace UpdateSix
open Ax86.X87 Ax86.CaseStudies.Bully.Steering
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def sample : TailData := TailData.fromWords false 0x3f000000 0x3e800000 64
  ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
example : sample.Domain := by
  constructor
  · constructor <;> native_decide
  · constructor <;> native_decide
  · constructor <;> native_decide
  · native_decide
  · native_decide
example : (finite (loaded32 0xbf800000)).toOption = some ⟨true,2^63,-63⟩ := by native_decide
example : ¬ Normal32 0x00000001 := fun h => (by decide : ¬ 0 < ((0x00000001 : Word32).extractLsb' 23 8).toNat) h.lo
example : (match tick {State.initial with
    eip := 0x6138e9
    memory := overlay (fun _ => none) 0x6138e9 [0x7a,0x63]
    flags := {State.initial.flags with pf := none}} with
  | .error (.undefinedCondition 10) => true | _ => false) = true := by decide
end UpdateSix

namespace VelocityRegression
open Ax86.CaseStudies.Bully.Velocity Ax86.CaseStudies.Bully.Steering Ax86.X87
def putWord (m : Memory) (a w : Word32) :=
  overlay m a ((List.range 4).map fun i => BitVec.ofNat 8 (w.toNat / 256^i))
def fixture (pc : Address) (bs : List Word8) (mass : Word32 := 0x40000000) : State :=
  let m := overlay (fun _ => some 0) pc bs
  let m := putWord (putWord (putWord m 0x1124 0x3f800000) 0x1128 0x40000000) 0x112c 0x40800000
  let m := putWord (putWord (putWord m 0x20c0 0x40000000) 0x20c4 0xc0800000) 0x20c8 0x40000000
  let m := putWord (putWord (putWord m 0x1158 mass) 0x2010 0x3f000000) 0x2004 0x3f000000
  {State.initial with eip := pc, memory := m, regs := fun r =>
    if r == .esi then 0x1000 else if r == .esp then 0x2000 else 0x1124}

def check (n : Nat) (s : State) (ip x y z : Word32) : Bool :=
  match runFuel n s with
  | .error _ => false
  | .ok t => t.eip == ip && t.memory.read32 0x1124 == some x &&
      t.memory.read32 0x1128 == some y && t.memory.read32 0x112c == some z &&
      t.fpu.status.top == 0 && t.fpu.st 0 == none && t.regs .esp == 0x2000
example : check 22 (fixture 0x46a7e9 impulse) 0x46a850 0x40000000 0 0x40a00000 := by native_decide
example : check 11 (fixture 0x614fc1 (inlineScale.drop 29)) 0x614fdd
    0x3f000000 0x3f800000 0x40000000 := by native_decide
example : check 11 (fixture 0x88a482 (shared.drop 2)) 0x88a49e
    0x3f000000 0x3f800000 0x40000000 := by native_decide
example : (match runFuel 3 (fixture 0x46a7e9 impulse 0) with
  | .error (.fpUnsupported .zeroDivisor) => true | _ => false) = true := by native_decide
end VelocityRegression

namespace DivisionRegression
open Ax86.X87
def pair (a b : Extended) : Stack :=
  { slots := fun i => if i = 0 then some a else if i = 1 then some b else none }
def one : Extended := ⟨false,16383,0x8000000000000000⟩
def zero : Extended := ⟨false,0,0⟩
example : (match divide (pair zero zero) 1 false false with
  | .error .invalidDivision => true | _ => false) = true := by decide
example : (match divide (pair one ⟨false,0,1⟩) 1 false false with
  | .error .denormal => true | _ => false) = true := by decide
example : (match divide (pair one ⟨false,32767,0x8000000000000000⟩) 1 false false with
  | .error .special => true | _ => false) = true := by decide
example : (match divide (pair ⟨false,32766,0x8000000000000000⟩ ⟨false,1,0x8000000000000000⟩) 1 false false with
  | .error .overflow => true | _ => false) = true := by native_decide
example : (match divide (pair ⟨false,1,0x8000000000000000⟩ ⟨false,32766,0x8000000000000000⟩) 1 false false with
  | .error .tiny => true | _ => false) = true := by native_decide
example : (match divide (pair ⟨true,0,0⟩ one) 1 false false with
  | .ok t => t.st 0 == some ⟨true,0,0⟩ | _ => false) = true := by native_decide
end DivisionRegression

namespace VelocityRegression
open Ax86.CaseStudies.Bully.Velocity Ax86.CaseStudies.Bully.Steering Ax86.X87

-- A non-dyadic reciprocal. The final X result differs by one binary32
-- ulp from rounding 1 + 2/3 directly.
def thirds : State :=
  {fixture 0x46a7e9 impulse 0x40400000 with fpu := {control := 0x027f}}
example : (match runFuel 19 thirds with
  | .ok t => t.eip == 0x46a840 && t.memory.read32 0x2010 == some 0x3eaaaaab &&
    t.memory.read32 0x2004 == some 0x3f2aaaab && t.memory.read32 0x2008 == some 0xbfaaaaab &&
    t.memory.read32 0x200c == some 0x3f2aaaab && t.memory.read32 0x1124 == some 0x3fd55556 &&
    t.memory.read32 0x1128 == some 0x3f2aaaaa && t.memory.read32 0x112c == some 0x40800000
  | _ => false) = true := by native_decide

def helperTest : State :=
  let s := fixture 0x88a480 shared
  {s.setReg .eax 0xdeadbeef with memory := putWord s.memory 0x2000 0x12345678}
example : (match runFuel 13 helperTest with
  | .ok t => t.eip == 0x12345678 && t.regs .eax == 0x1124 && t.regs .esp == 0x2008 &&
    t.memory.read32 0x1124 == some 0x3f000000 && t.memory.read32 0x1128 == some 0x3f800000 &&
    t.memory.read32 0x112c == some 0x40000000 && t.fpu.status.top == 0
  | _ => false) = true := by native_decide

def checkCall (b : Bool) : Bool :=
  let s := fixture (Power.pc b) (Power.code b)
  let m := overlay s.memory (Power.literal b) (if b then baseInline else baseShared)
  match runFuel 3 {s with memory := putWord m 0xc1a9a4 0x3e800000} with
  | .ok t => t.eip == 0x85cb70 && t.memory.read32 0x1ffc == some (Power.pc b+17) &&
    t.fpu.st 0 == some (loaded32 0x3e800000) && t.fpu.st 1 == some (Power.coeff b)
  | _ => false
example : checkCall true && checkCall false := by native_decide
example : (match runFuel 12 {fixture 0x614fb5 (inlineScale.drop 17) with
    fpu := { slots := fun i => if i = 0 then some (loaded32 0x3e800000) else none }} with
  | .ok t => t.eip == 0x614fd7 && t.memory.read32 0x2010 == some 0x3e800000 &&
      t.memory.read32 0x1124 == some 0x3e800000 && t.memory.read32 0x1128 == some 0x3f000000
  | _ => false) = true := by native_decide
end VelocityRegression

namespace VelocityRegression
open Ax86.CaseStudies.Bully.Velocity Ax86.X87

-- Instantiate the symbolic preconditions, independently of runFuel.
private def scratchWrite (m : Memory) (a w : Word32) :=
  (m.write32 a w).getD m
private theorem mapped {m : Memory} {a w : Word32}
    (h : (m.write32 a w).isSome = true) : m.write32 a w = some (scratchWrite m a w) := by
  unfold scratchWrite
  cases e : m.write32 a w <;> simp [e] at h ⊢

private theorem packed {r : Except Limit Word32} {w : Word32} (h : r.toOption = some w) :
    r = .ok w := by cases r <;> simp [Except.toOption] at h ⊢; exact h

private def m0 := scratchWrite thirds.memory 0x2010 0x3eaaaaab
private def m1 := scratchWrite m0 0x2004 0x3f2aaaab
private def m2 := scratchWrite m1 0x2008 0xbfaaaaab
private def m3 := scratchWrite m2 0x200c 0x3f2aaaab

private theorem fetched {m : Memory} {pc : Address} {bs : List Word8}
    (h : (List.range bs.length).all (fun i => m (pc+BitVec.ofNat 32 i) == bs[i]?) = true) :
    BytesAt m pc bs := by
  induction bs generalizing pc with
  | nil => trivial
  | cons b bs ih =>
    simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at h
    constructor
    · simpa using h 0 (by simp)
    · apply ih
      simp only [List.all_eq_true,List.mem_range,beq_iff_eq]
      intro i hi
      rw [BitVec.add_assoc, BitVec.add_comm 1]
      simpa [BitVec.ofNat_add] using h (i+1) (by simp [hi])

private theorem protectedBytes {m : Memory} {pc a : Address} {bs : List Word8}
    (h : BytesAt m pc bs)
    (sep : ∀ i : Fin bs.length, Memory.Away32 a (pc+BitVec.ofNat 32 i.val)) :
    CodeAt m pc bs a := ⟨h,fun i hi => sep ⟨i,hi⟩⟩

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
macro "checkRange" : tactic =>
  `(tactic| repeat' first | apply Range.mk | apply ExtendedRange.mk | apply SingleRange.mk | apply Normal32.mk | apply Product.mk | apply packed | native_decide)

private theorem validEntry : Entry thirds 0x40400000 53 := by
  exact ⟨rfl,⟨⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl,⟨by decide,by decide⟩,by native_decide,
    fetched (by native_decide),fetched (by native_decide)⟩

private theorem validInputs : Inputs thirds (decoded32 0x40400000) 53
    0x40000000 0xc0800000 0x40000000 0x3eaaaaab 0x3f2aaaab 0xbfaaaaab 0x3f2aaaab
    m0 m1 m2 m3 := by
  constructor
  all_goals first | exact fetched (by native_decide) | exact mapped (by native_decide) | checkRange

private theorem validFinish : Finish thirds m3 0x3f800000 0x40000000 0x3f2aaaab 0xbfaaaaab 53 := by
  constructor
  all_goals first
    | exact fetched (by native_decide)
    | exact protectedBytes (fetched (by native_decide)) (by unfold Memory.Away32; native_decide)
    | (unfold Separate Memory.Away32; native_decide)
    | checkRange

example : ∃ t, runFuel 19 thirds = .ok t ∧ t.eip = 0x46a840 := by
  obtain ⟨_,r,i,_⟩ := prepared validEntry validInputs validFinish
  obtain ⟨t,rt,post,_⟩ := linear_impulse_execution i
  exact ⟨t,joinRun (n := 13) (m := 6) r rt,post.ip⟩

example (pick : VC.Schedule) : ∃ t, VC.replay pick 19 thirds = .ok t ∧ t.eip = 0x46a840 ∧
    t.regs = thirds.regs ∧ VC.Frame (writes thirds) thirds.memory t.memory := by
  obtain ⟨_,r,i,_⟩ := prepared validEntry validInputs validFinish
  obtain ⟨t,rt,post,_⟩ := linear_impulse_execution i
  have run := joinRun (n := 13) (m := 6) r rt
  obtain ⟨g,rr⟩ := impulse_stable validEntry validInputs validFinish run pick thirds.flags
  exact ⟨{t with flags := g},rr,post.ip,impulse_frame (t := t) validEntry validInputs validFinish run⟩

private theorem validHorizontal : HorizontalInput thirds 0x40400000 53
    0x40000000 0xc0800000 0x40000000 0x3eaaaaab 0x3f2aaaab 0xbfaaaaab 0x3f2aaaab
    0x3f800000 0x40000000 := by
  have e := validEntry
  have v := validInputs
  have f := validFinish
  refine ⟨e.ip,e.cfg,e.free,e.free2,e.normal,e.read,v.pos,v.nz,v.ext,v.lo,v.range,v.pack,
    v.x,v.y,v.zed,v.rx,v.ry,v.rz,by native_decide,by native_decide,f.nx,f.ny,f.nj,f.nk,
    f.ax,f.ay,?_,?_,?_⟩
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact ⟨0x3f000000,by native_decide⟩
    · exact ⟨0x3f000000,by native_decide⟩
    · exact ⟨0,by native_decide⟩
    · exact ⟨0,by native_decide⟩
  · intro a ha b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
    rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl <;>
      unfold Separate Memory.Away32 <;> native_decide
  · have h : ∀ i : Fin 87, ¬ writes thirds (0x46a7e9 + BitVec.ofNat 32 i.val) := by
      unfold writes VC.word Memory.Away32
      native_decide
    exact fun i hi => h ⟨i,hi⟩

example : BytesAt thirds.memory 0x46a7e9 horizontal := fetched (by native_decide)

def gateIP (v : Word32) : Option Word32 :=
  let s := fixture 0x85cb70 (Power.compareSite.bytes ++ Power.jzSite.bytes)
  (runFuel 2 {s with memory := putWord s.memory 0x020eacc0 v}).toOption.map State.eip

example : gateIP 0 = some 0x85cbab := by native_decide
example : gateIP 0x80000000 = some 0x85cb79 := by native_decide
example : executeMemory (.cmpImm Power.selector 0) State.initial =
    .error (.read 0x020eacc0) := rfl
example : (decodePacket [0x2e,0x90]).toOption.isNone = true := by native_decide
example : (Image.pe ⟨#[77,90]⟩).isNone = true := by native_decide
example : (Image.elf ⟨#[127,69,76,70]⟩).isNone = true := by native_decide
example : (VC.Term.add (.lit 255) (.lit 2) : VC.Term 8).norm = .lit 1 := rfl
end VelocityRegression

namespace EngineRegression
open Ax86.VC
example : classify (.fpUnsupported .denormal) = .unsupportedFP .denormal := rfl
example (s : State) : ¬ generate (.blocked (.missing 0)) (fun _ => True) s := by
  simp [generate]
example : unfoldCFG (fun _ => none) 1 4 = .blocked (.missing 4) := rfl
example : unfoldCFG Examples.Conditional.graph 0 0x1000 = .blocked (.exhausted 0x1000) := rfl

def call : Site := ⟨0,[0xe8,1,0,0,0],⟨.call 1,5⟩,by ax86_decode,by decide⟩
example : unfoldCFG (fun _ => some call) 2 0 = .blocked (.call 0 6) := rfl
example (s : State) (h : s.flags.zf = none) :
    Expr.eval s (jumpIf 4 8 2) = .error (.undefinedCondition 4) := by
  change (match (s.flags.zf.bind fun b => some (b != false)) with
    | none => Except.error (Fault.undefinedCondition 4)
    | some b => .ok {s with eip := if b then advanceIP s 2+8 else advanceIP s 2}) = _
  rw [h]; rfl
example : Expr.eval State.initial (write (.lit 9) (.lit 4) 2) =
    .error (.data (.write 9)) := rfl
example (a : Address) : ∀ p, word (a+4) p → ¬ word a p := by ax86_separate
example : (do
    let m ← Expr.eval State.initial (Expr.store (.lit (fun _ => some 0))
      (.lit 0xffffffff) (.lit 0x12345678))
    Expr.eval State.initial (Expr.load (.lit m) (.lit 0))) = some 0x00123456 := by decide
example : Expr.eval State.initial (Expr.select (.lit true)
    (Expr.add (.lit 255) (.lit 2) : Expr.BV 8) (.lit 0)) = 1 := by rfl
example : ¬ CheckedWrite ⟨fun _ => True,fun _ => False,fun _ => True⟩
    State.initial.memory State.initial.memory 0 2 := by
  intro h
  exact h.1 0 (by simp [word,Memory.Away32])
end EngineRegression

namespace EngineRegression
open VC
def nop : Site := ⟨0x1000,[0x90],⟨.linear (.register ⟨.nop,1⟩),1⟩,by ax86_decode,by decide⟩
example (s : State) (ip : s.eip = nop.pc) (code : BytesAt s.memory nop.pc nop.bytes) :
    generate (.node nop (fun _ => .done)) (fun t => t.eip = s.eip + 1) s := by
  ax86_step
  exact ⟨_,rfl,rfl⟩

-- Neither an absent instruction nor a decoded store to unmapped memory can
-- discharge a safety VC, even with the trivial postcondition.
example (s : State) (h : s.memory.write32 (Examples.Conditional.ptr s)
    (Examples.Conditional.value s) = none) :
    ¬ generate (.line Examples.Conditional.mov .done) (fun _ => True) s := by
  intro proof
  obtain ⟨_,hyp⟩ := proof
  obtain ⟨t,run,_⟩ := hyp none
  rw [lift_sound] at run
  simp [Examples.Conditional.mov,dispatch,step,executeMemory,EffectiveAddress.eval,
    prepare,Examples.Conditional.ptr,Examples.Conditional.value] at run h
  rw [h] at run
  contradiction
end EngineRegression

namespace Ax86.StructuredTests
open VC
example (g : Graph) : expand g (some 7) 0 7 = .blocked (.exhausted 7) := rfl
example : expand (fun _ => none) none 2 12 = .blocked (.missing 12) := rfl
example {a b : Plan} {s : State} {P Q : State → Prop}
    (h : generate a P s) (k : ∀ t, P t → generate b Q t) :
    generate (a.append b) Q s := by
  ax86_contract h
  exact k
open Examples.Fill in
example {s target} (h : Examples.Fill.Pre s target) :
    Total (Examples.Fill.Post s target) s := by
  ax86_loop (initial h) using (iteration h)
example (xs : List Word8) :
    decodeSequence 6 (Examples.Fill.bytes ++ xs) = .ok
      ([Examples.Conditional.test.packet,Examples.Fill.je.packet,Examples.Fill.dec.packet,
        Examples.Fill.mov.packet,Examples.Fill.back.packet,Examples.Fill.exitSite.packet],xs) :=
  Examples.Fill.encoding.correct xs
example (xs : List Word8) :
    decodeSequence 3 (((CaseStudies.Bully.Velocity.impulse.drop 8).take 10) ++ xs) = .ok
      ([CaseStudies.Bully.Velocity.InverseFlow.divide.packet,
        CaseStudies.Bully.Velocity.InverseFlow.spill.packet,
        CaseStudies.Bully.Velocity.InverseFlow.reload.packet],xs) :=
  CaseStudies.Bully.Velocity.InverseFlow.encoding.correct xs
end Ax86.StructuredTests
