import Ax86.X87.Execute
import Ax86.Binary.Stack
import Ax86.Binary.ModRM

namespace Ax86

/-- IA-32 (CS override supported on LEA only), default operand and address sizes both 32. -/
inductive Action where
  | linear (op : Operation)
  | lea (dst : Reg32) (addr : EffectiveAddress)
  | jump (delta : Word32)
  | branch (cc : BitVec 4) (delta : Word32)
  | call (delta : Word32)
  | ret (cleanup : Word16)
  | leave
  | fp (i : X87.Instr)
  deriving Repr

structure Packet where
  action : Action
  length : Nat
  deriving Repr

abbrev Parser32 (α : Type) := List Word8 → Except DecodeError (α × List Word8)

private def byteP : Parser32 Word8
  | [] => .error .truncated
  | b :: bs => .ok (b, bs)

private def wordP : Parser32 Word32
  | a :: b :: c :: d :: bs => .ok (littleEndian32 a b c d, bs)
  | _ => .error .truncated

private def signedP (bs : List Word8) : Except DecodeError (Word32 × List Word8) := do
  let (v, rest) ← byteP bs
  return (v.signExtend 32, rest)

inductive RM32 where
  | reg (r : Reg32)
  | mem (a : EffectiveAddress)
  deriving Repr

private def asReg (op : Word8) (n : Nat) : Except DecodeError Reg32 :=
  match regFromCode n with
  | some r => .ok r
  | none => .error (.unsupported op)

/-- Decode the r/m field and consume exactly its optional SIB and displacement. -/
def parseRM (b : Word8) : Parser32 RM32 := fun bs => do
  let m := decodeModRM b
  if m.mode == 3 then return (.reg (← asReg b m.rm), bs)
  let (base, idx, scale, rest) ←
    if m.rm == 4 then do
      let (sib, tail) ← byteP bs
      let fields := decodeModRM sib
      let idx := if fields.reg == 4 then none else regFromCode fields.reg
      pure (fields.rm, idx, BitVec.ofNat 2 fields.mode, tail)
    else pure (m.rm, none, 0#2, bs)
  let absolute := m.mode == 0 && base == 5
  let (disp, tail) ←
    if absolute || m.mode == 2 then wordP rest
    else if m.mode == 1 then signedP rest
    else pure (0#32, rest)
  return (.mem ⟨if absolute then none else regFromCode base, idx, scale, disp⟩, tail)

private def group : Nat → Option ALU
  | 0 => some .add | 1 => some .bor | 4 => some .band
  | 5 => some .sub | 6 => some .bxor | 7 => some .cmp
  | _ => none

private def regAction (i : Instruction) (n : Nat) : Action :=
  .linear (.register ⟨i, n⟩)

private def byteReg (op : Word8) (n : Nat) : Except DecodeError Reg8 :=
  match [Reg8.al,.cl,.dl,.bl,.ah,.ch,.dh,.bh][n]? with
  | some r => .ok r
  | none => .error (.unsupported op)

private def parseFP (op : Word8) : Parser32 Action := fun bs => do
  let (b, rest) ← byteP bs
  let m := decodeModRM b
  let j := b.truncate 3
  if m.mode == 3 then
    let i ← match op.toNat, m.reg with
      | 217, 0 => pure (X87.Instr.dup j)
      | 223, 4 => if b == 224 then pure (.saveSW none) else throw (.unsupported op)
      | 216, 2 => pure (.compareReg j false)
      | 216, 3 => pure (.compareReg j true)
      | 221, 3 => pure (.storeRegPop j)
      | 217, 1 => pure (.exchange j)
      | 217, 5 =>
        if b == 232 || b == 238 then pure (.constant (b == 232)) else throw (.unsupported op)
      | 217, 4 =>
        if b == 224 || b == 225 then pure (.sign (b == 225)) else throw (.unsupported op)
      | 216, 0 => pure (.reg .add j false)
      | 216, 1 => pure (.reg .mul j false)
      | 216, 4 => pure (.reg .sub j false)
      | 216, 5 => pure (.reg .subr j false)
      | 222, 0 => pure (.reg .add j true)
      | 222, 1 => pure (.reg .mul j true)
      | 222, 4 => pure (.reg .subr j true)
      | 222, 5 => pure (.reg .sub j true)
      | 216, 6 => pure (.divReg j false false)
      | 216, 7 => pure (.divReg j true false)
      | 222, 6 => pure (.divReg j true true)
      | 222, 7 => pure (.divReg j false true)
      | _, _ => throw (.unsupported op)
    return (.fp i, rest)
  let (.mem a, tail) ← parseRM b rest | throw (.unsupported op)
  let i ← match op.toNat, m.reg with
    | 217, 0 => pure (X87.Instr.load a)
    | 221, 0 => pure (.loadDouble a)
    | 219, 0 => pure (.loadInt a)
    | 220, 0 => pure (.memDouble .add a)
    | 220, 1 => pure (.memDouble .mul a)
    | 220, 4 => pure (.memDouble .sub a)
    | 220, 5 => pure (.memDouble .subr a)
    | 217, 5 => pure (.loadCW a)
    | 217, 7 => pure (.saveCW a)
    | 221, 7 => pure (.saveSW (some a))
    | 216, 2 => pure (.compareMem a false)
    | 216, 3 => pure (.compareMem a true)
    | 217, 2 => pure (.store a false)
    | 217, 3 => pure (.store a true)
    | 216, 0 => pure (.mem .add a)
    | 216, 1 => pure (.mem .mul a)
    | 216, 4 => pure (.mem .sub a)
    | 216, 5 => pure (.mem .subr a)
    | _, _ => throw (.unsupported op)
  return (.fp i, tail)

private def parseAction : Parser32 Action := fun bytes => do
  let (op, bs) ← byteP bytes
  let k := op.toNat
  if k == 216 || k == 217 || k == 219 || k == 220 || k == 222 || k == 221 || k == 223 then return ← parseFP op bs
  -- LEA computes the effective offset without dereferencing a segment.
  if k == 0x2e then
    let (second, rest) ← byteP bs
    if second != 0x8d then throw (.unsupported op)
    let (b, args) ← byteP rest
    let dst ← asReg second (decodeModRM b).reg
    let (.mem a, tail) ← parseRM b args | throw (.unsupported op)
    return (.lea dst a, tail)
  if k == 0xc3 then return (.ret 0, bs)
  if k == 0xc2 then
    let (l, rest) ← byteP bs
    let (h, tail) ← byteP rest
    return (.ret (h ++ l), tail)
  if k == 0xc9 then return (.leave, bs)
  if k == 0xe8 || k == 0xe9 || k == 0xeb then
    let (d, tail) ← if k == 0xeb then signedP bs else wordP bs
    return (if k == 0xe8 then .call d else .jump d, tail)
  if k == 0xf6 then
    let (b, rest) ← byteP bs
    let m := decodeModRM b
    if m.mode != 3 || m.reg != 0 then throw (.unsupported op)
    let dst ← byteReg op m.rm
    let (v, tail) ← byteP rest
    return (regAction (.testByteImm dst v) 3, tail)
  if k == 0x30 || k == 0x32 then
    let (b, tail) ← byteP bs
    let m := decodeModRM b
    if m.mode != 3 then throw (.unsupported op)
    let r ← byteReg op m.reg
    let s ← byteReg op m.rm
    let i := if k == 0x32 then Instruction.xorByte r s else .xorByte s r
    return (regAction i 2, tail)
  if k == 15 || (112 ≤ k && k < 128) then
    let (cc, rest) ← if k == 15 then byteP bs else pure (op, bs)
    if k == 15 && (cc == 0xb6 || cc == 0xbe) then
      let (b, tail) ← byteP rest
      let m := decodeModRM b
      if m.mode != 3 then throw (.unsupported op)
      let r ← asReg op m.reg
      let src ← byteReg op m.rm
      return (regAction (.extendByte (cc == 0xbe) r src) 3, tail)
    if k == 15 && cc.toNat / 16 != 8 then throw (.unsupported op)
    let (d, tail) ← if k == 15 then wordP rest else signedP rest
    return (.branch (cc.truncate 4) d, tail)
  if 64 ≤ k && k < 80 then
    let r ← asReg op (k % 8)
    return (regAction (.unary (if k < 72 then .inc else .dec) r) 1, bs)
  if 176 ≤ k && k < 184 then
    let (v, tail) ← byteP bs
    let r ← byteReg op (k % 8)
    return (regAction (.movByte r v) 2, tail)
  if k == 0xc7 then
    let (b, rest) ← byteP bs
    if (decodeModRM b).reg != 0 then throw (.unsupported op)
    let (rm, left) ← parseRM b rest
    let (v, tail) ← wordP left
    let n := bytes.length - tail.length
    match rm with
    | .reg r => return (regAction (.movImm r v) n, tail)
    | .mem a => return (.linear (.memory (.storeImm a v) n), tail)
  if k == 137 || k == 139 || k == 141 then
    let (b, rest) ← byteP bs
    let dst ← asReg op (decodeModRM b).reg
    let (operand, tail) ← parseRM b rest
    let n := bytes.length - tail.length
    match operand with
    | .reg _ =>
      let some i := decodeRegisterMov op b | throw (.unsupported op)
      return (regAction i n, tail)
    | .mem a =>
      if k == 141 then return (.lea dst a, tail)
      let i := if k == 137 then MemoryInstruction.store a dst else .load dst a
      return (.linear (.memory i n), tail)
  if k == 129 || k == 131 || k == 247 || k == 255 || k == 133 ||
      (k < 64 && (k % 8 == 1 || k % 8 == 3) && (group (k / 8)).isSome) then
    let (b, rest) ← byteP bs
    let m := decodeModRM b
    if (k == 129 || k == 131) && m.reg == 7 && m.mode != 3 then
      let (.mem a, args) ← parseRM b rest | throw (.unsupported op)
      let (v, tail) ← if k == 131 then signedP args else wordP args
      return (.linear (.memory (.cmpImm a v) (bytes.length - tail.length)), tail)
    if m.mode != 3 then throw (.unsupported op)
    let r ← asReg op m.rm
    if k == 247 || k == 255 then
      let u ← match k, m.reg with
        | 247, 2 => pure Unary32.bnot
        | 247, 3 => pure Unary32.neg
        | 255, 0 => pure Unary32.inc
        | 255, 1 => pure Unary32.dec
        | _, _ => throw (.unsupported op)
      return (regAction (.unary u r) 2, rest)
    if k == 129 || k == 131 then
      let some a := group m.reg | throw (.unsupported op)
      let (v, tail) ← if k == 131 then signedP rest else wordP rest
      return (regAction (.alu a r (.imm v)) (if k == 131 then 3 else 6), tail)
    let src ← asReg op m.reg
    let some a := (if k == 133 then some ALU.test else group (k / 8)) |
      throw (.unsupported op)
    let i := if k % 8 == 3 then Instruction.alu a src (.reg r) else .alu a r (.reg src)
    return (regAction i 2, rest)
  let (i, tail) ← decodeOperation bytes
  return (.linear i, tail)

def decodePacket : Parser32 Packet := fun bytes => do
  let (a, tail) ← parseAction bytes
  return (⟨a, bytes.length - tail.length⟩, tail)

theorem decode_length {bs tail : List Word8} {p : Packet}
    (h : decodePacket bs = .ok (p, tail)) : p.length = bs.length - tail.length := by
  unfold decodePacket at h
  cases e : parseAction bs with
  | error err => rw [e] at h; contradiction
  | ok pair =>
    obtain ⟨a, t⟩ := pair
    rw [e] at h
    change Except.ok _ = _ at h
    cases h
    rfl
end Ax86

namespace Ax86
theorem modRM_fields (b : Word8) :
    (decodeModRM b).mode < 4 ∧ (decodeModRM b).reg < 8 ∧ (decodeModRM b).rm < 8 ∧
    64 * (decodeModRM b).mode + 8 * (decodeModRM b).reg + (decodeModRM b).rm = b.toNat := by
  unfold decodeModRM
  have := b.isLt
  dsimp
  omega
end Ax86

namespace Ax86
/-- Low eight bits interpreted by the two's-complement definition. -/
def signedByte (b : Word8) : Int :=
  if b.toNat < 128 then b.toNat else (b.toNat : Int) - 256

theorem disp8_value (b : Word8) : (b.signExtend 32).toInt = signedByte b := by
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_cond]
  unfold signedByte
  split <;> split <;> omega

theorem disp8_bits (b : Word8) : BitVec.ofInt 32 (signedByte b) = b.signExtend 32 := by
  rw [← disp8_value, BitVec.ofInt_toInt]

/-- For Mod=01, r/m=100, every SIB uses a real base, including EBP.
    Index 100 means no index, independently of scale. -/
theorem sib_disp8 (sib disp : Word8) (tail : List Word8) :
    parseRM 0x44 (sib :: disp :: tail) =
      .ok (.mem ⟨regFromCode (sib.toNat % 8),
        if sib.toNat / 8 % 8 == 4 then none else regFromCode (sib.toNat / 8 % 8),
        BitVec.ofNat 2 (sib.toNat / 64), BitVec.ofInt 32 (signedByte disp)⟩, tail) := by
  rw [disp8_bits]
  rfl

theorem sib_reassemble (b : Word8) :
    (b.extractLsb' 6 2).toNat = (decodeModRM b).mode ∧
    (b.extractLsb' 3 3).toNat = (decodeModRM b).reg ∧
    (b.extractLsb' 0 3).toNat = (decodeModRM b).rm := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, decodeModRM, Nat.shiftRight_eq_div_pow]
  have := b.isLt
  simp [Nat.mod_eq_of_lt (show b.toNat / 64 < 4 by omega)]

/-- Independent encoding grammar for a small, explicitly scoped subset.
    No rule mentions a parser. Length is fixed by the architectural form. -/
inductive Encoding : List Word8 → Packet → Prop where
  | cmpAbsolute8 (a b c d v : Word8) : Encoding [0x83,0x3d,a,b,c,d,v]
      ⟨.linear (.memory (.cmpImm {displacement := littleEndian32 a b c d}
        (BitVec.ofInt 32 (signedByte v))) 7),7⟩
  | cmpAbsolute32 (a b c d w x y z : Word8) : Encoding [0x81,0x3d,a,b,c,d,w,x,y,z]
      ⟨.linear (.memory (.cmpImm {displacement := littleEndian32 a b c d}
        (littleEndian32 w x y z)) 10),10⟩
  | csLeaESI (a b c d : Word8) : Encoding [0x2e,0x8d,0xb4,0x26,a,b,c,d]
      ⟨.lea .esi {base := some .esi,displacement := littleEndian32 a b c d},8⟩
  | leaESIsib (v : Word8) : Encoding [0x8d,0x74,0x26,v]
      ⟨.lea .esi {base := some .esi,displacement := BitVec.ofInt 32 (signedByte v)},4⟩
  | leaESI (v : Word8) : Encoding [0x8d,0x76,v]
      ⟨.lea .esi {base := some .esi,displacement := BitVec.ofInt 32 (signedByte v)},3⟩
  | leaEDX (v : Word8) : Encoding [0x8d,0x42,v]
      ⟨.lea .eax {base := some .edx,displacement := BitVec.ofInt 32 (signedByte v)},3⟩
  | sibEAX : Encoding [0x89,0x04,0x81]
      ⟨.linear (.memory (.store {base := some .ecx,index := some .eax,scale := 2} .eax) 3),3⟩
  | addEAXi8 (v : Word8) : Encoding [0x83,0xc0,v]
      ⟨.linear (.register ⟨.alu .add .eax (.imm (BitVec.ofInt 32 (signedByte v))),3⟩),3⟩
  | subEDXi8 (v : Word8) : Encoding [0x83,0xea,v]
      ⟨.linear (.register ⟨.alu .sub .edx (.imm (BitVec.ofInt 32 (signedByte v))),3⟩),3⟩
  | testEAX : Encoding [0x85,0xc0]
      ⟨.linear (.register ⟨.alu .test .eax (.reg .eax),2⟩),2⟩
  | testDL (v : Word8) : Encoding [0xf6,0xc2,v]
      ⟨.linear (.register ⟨.testByteImm .dl v,3⟩),3⟩
  | copyEAX : Encoding [0x89,0xc2]
      ⟨.linear (.register ⟨.movReg .edx .eax,2⟩),2⟩
  | decEDX : Encoding [0x4a] ⟨.linear (.register ⟨.unary .dec .edx,1⟩),1⟩
  | incEAX : Encoding [0x40] ⟨.linear (.register ⟨.unary .inc .eax,1⟩),1⟩
  | sibIndex : Encoding [0x89,0x14,0x91] ⟨.linear (.memory (.store {base := some .ecx,index := some .edx,scale := 2} .edx) 3),3⟩
  | leaECX (d : Word8) : Encoding [0x8d,0x41,d] ⟨.lea .eax {base := some .ecx,displacement := BitVec.ofInt 32 (signedByte d)},3⟩
  | nearCall (a b c d : Word8) : Encoding [0xe8,a,b,c,d] ⟨.call (littleEndian32 a b c d),5⟩
  | divPop : Encoding [0xde,0xf1] ⟨.fp (.divReg 1 true true),2⟩
  | testEDX : Encoding [0x85,0xd2] ⟨.linear (.register ⟨.alu .test .edx (.reg .edx),2⟩),2⟩
  | storeEDX : Encoding [0x89,0x11] ⟨.linear (.memory (.store {base := some .ecx} .edx) 2),2⟩
  | nop : Encoding [0x90] ⟨.linear (.register ⟨.nop, 1⟩), 1⟩
  | ret : Encoding [0xc3] ⟨.ret 0, 1⟩
  | movEBPESP (d : Word8) : Encoding [0x89,0x6c,0x24,d]
      ⟨.linear (.memory (.store {base := some .esp, displacement := BitVec.ofInt 32 (signedByte d)} .ebp) 4),4⟩
  | movImmESP (d a b c e : Word8) : Encoding [0xc7,0x44,0x24,d,a,b,c,e]
      ⟨.linear (.memory (.storeImm {base := some .esp, displacement := BitVec.ofInt 32 (signedByte d)}
        (littleEndian32 a b c e)) 8),8⟩
  | addESPi8 (v : Word8) : Encoding [0x83,0xc4,v]
      ⟨.linear (.register ⟨.alu .add .esp (.imm (BitVec.ofInt 32 (signedByte v))),3⟩),3⟩
  | jp (d : Word8) : Encoding [0x7a,d] ⟨.branch 10 (BitVec.ofInt 32 (signedByte d)),2⟩
  | testAH (v : Word8) : Encoding [0xf6,0xc4,v]
      ⟨.linear (.register ⟨.testByteImm .ah v,3⟩),3⟩
  | xorAL : Encoding [0x32,0xc0] ⟨.linear (.register ⟨.xorByte .al .al, 2⟩), 2⟩
  | jmp (d) : Encoding [0xeb,d] ⟨.jump (BitVec.ofInt 32 (signedByte d)), 2⟩
  | jz (d) : Encoding [0x74,d] ⟨.branch 4 (BitVec.ofInt 32 (signedByte d)), 2⟩
  | jnz (d) : Encoding [0x75,d] ⟨.branch 5 (BitVec.ofInt 32 (signedByte d)), 2⟩

theorem Encoding.length_eq {bs p} (h : Encoding bs p) : p.length = bs.length := by
  cases h <;> rfl

theorem Encoding.decode {bs p} (h : Encoding bs p) (tail : List Word8) :
    decodePacket (bs ++ tail) = .ok (p, tail) := by
  have aux (a : Action) (code : List Word8)
      (hp : parseAction (code ++ tail) = .ok (a, tail)) :
      decodePacket (code ++ tail) = .ok (⟨a, code.length⟩, tail) := by
    unfold decodePacket
    rw [hp, List.length_append]
    change Except.ok (Packet.mk a (code.length + tail.length - tail.length), tail) = _
    rw [Nat.add_sub_cancel]
  cases h <;> try rw [disp8_bits]
  all_goals apply aux
  all_goals try rfl
  case cmpAbsolute8 a b c d v =>
    change Except.ok (Action.linear (Operation.memory (.cmpImm _ _) 
      (([0x83,0x3d,a,b,c,d,v] ++ tail).length - tail.length)),tail) = _
    rw [List.length_append,Nat.add_sub_cancel]
    rfl
  case cmpAbsolute32 a b c d w x y z =>
    change Except.ok (Action.linear (Operation.memory (.cmpImm _ _) 
      (([0x81,0x3d,a,b,c,d,w,x,y,z] ++ tail).length - tail.length)),tail) = _
    rw [List.length_append,Nat.add_sub_cancel]
    rfl
  case sibEAX =>
    change Except.ok (Action.linear (Operation.memory (.store _ .eax) 
      (([0x89,0x04,0x81] ++ tail).length - tail.length)),tail) = _
    rw [List.length_append,Nat.add_sub_cancel]
    rfl
  case copyEAX =>
    change Except.ok (Action.linear (Operation.register ⟨.movReg .edx .eax,
      (([0x89,0xc2] ++ tail).length - tail.length)⟩),tail) = _
    rw [List.length_append,Nat.add_sub_cancel]
    rfl
  case sibIndex =>
    change Except.ok (Action.linear (Operation.memory (MemoryInstruction.store _ .edx)
      (([0x89,0x14,0x91] ++ tail).length - tail.length)),tail) = _
    rw [List.length_append,Nat.add_sub_cancel]
    rfl
  case storeEDX =>
    change Except.ok (Action.linear (Operation.memory (MemoryInstruction.store _ .edx)
      (([0x89,0x11] ++ tail).length - tail.length)),tail) = _
    have hlen : ([0x89,0x11] ++ tail).length - tail.length = 2 := by simp; omega
    rw [hlen]; rfl
  case movEBPESP d =>
    change Except.ok (Action.linear (Operation.memory (MemoryInstruction.store _ .ebp) (([0x89,0x6c,0x24,d] ++ tail).length - tail.length)),tail) = _
    have hlen : ([0x89,0x6c,0x24,d] ++ tail).length - tail.length = 4 := by simp; omega
    rw [hlen]; rfl
  case movImmESP d a b c e =>
    change Except.ok (Action.linear (Operation.memory (MemoryInstruction.storeImm _ (littleEndian32 a b c e)) (([0xc7,0x44,0x24,d,a,b,c,e] ++ tail).length - tail.length)),tail) = _
    have hlen : ([0xc7,0x44,0x24,d,a,b,c,e] ++ tail).length - tail.length = 8 := by simp; omega
    rw [hlen]; rfl

/-- Scope is specified only by the leading bytes, with arbitrary trailing data. -/
inductive Covered : List Word8 → Prop where
  | cmpAbsolute8 (a b c d v xs) : Covered (0x83 :: 0x3d :: a :: b :: c :: d :: v :: xs)
  | cmpAbsolute32 (a b c d w x y z xs) : Covered (0x81 :: 0x3d :: a :: b :: c :: d :: w :: x :: y :: z :: xs)
  | csLeaESI (a b c d xs) : Covered (0x2e :: 0x8d :: 0xb4 :: 0x26 :: a :: b :: c :: d :: xs)
  | leaESIsib (v xs) : Covered (0x8d :: 0x74 :: 0x26 :: v :: xs)
  | leaESI (v xs) : Covered (0x8d :: 0x76 :: v :: xs)
  | leaEDX (v xs) : Covered (0x8d :: 0x42 :: v :: xs)
  | sibEAX (xs) : Covered (0x89 :: 0x04 :: 0x81 :: xs)
  | addEAXi8 (v xs) : Covered (0x83 :: 0xc0 :: v :: xs)
  | subEDXi8 (v xs) : Covered (0x83 :: 0xea :: v :: xs)
  | testEAX (xs) : Covered (0x85 :: 0xc0 :: xs)
  | testDL (v xs) : Covered (0xf6 :: 0xc2 :: v :: xs)
  | copyEAX (xs) : Covered (0x89 :: 0xc2 :: xs)
  | decEDX (xs) : Covered (0x4a :: xs)
  | incEAX (xs) : Covered (0x40 :: xs)
  | sibIndex (xs) : Covered (0x89 :: 0x14 :: 0x91 :: xs)
  | leaECX (d xs) : Covered (0x8d :: 0x41 :: d :: xs)
  | nearCall (a b c d xs) : Covered (0xe8 :: a :: b :: c :: d :: xs)
  | divPop (xs) : Covered (0xde :: 0xf1 :: xs)
  | testEDX (xs) : Covered (0x85 :: 0xd2 :: xs)
  | storeEDX (xs) : Covered (0x89 :: 0x11 :: xs)
  | nop (xs) : Covered (0x90 :: xs)
  | ret (xs) : Covered (0xc3 :: xs)
  | addESPi8 (v xs) : Covered (0x83 :: 0xc4 :: v :: xs)
  | jp (d xs) : Covered (0x7a :: d :: xs)
  | testAH (v xs) : Covered (0xf6 :: 0xc4 :: v :: xs)
  | xorAL (xs) : Covered (0x32 :: 0xc0 :: xs)
  | jmp (d xs) : Covered (0xeb :: d :: xs)
  | jz (d xs) : Covered (0x74 :: d :: xs)
  | jnz (d xs) : Covered (0x75 :: d :: xs)

theorem decoder_sound {bs p tail} (scope : Covered bs)
    (h : decodePacket bs = .ok (p, tail)) :
    ∃ code, bs = code ++ tail ∧ Encoding code p := by
  have aux (code rest : List Word8) (q : Packet) (he : Encoding code q)
      (hd : decodePacket (code ++ rest) = .ok (p, tail)) :
      ∃ front, code ++ rest = front ++ tail ∧ Encoding front p := by
    rw [he.decode] at hd
    cases hd
    exact ⟨_, rfl, he⟩
  cases scope with
  | cmpAbsolute8 a b c d v xs => exact aux _ xs _ (.cmpAbsolute8 a b c d v) h
  | cmpAbsolute32 a b c d w x y z xs => exact aux _ xs _ (.cmpAbsolute32 a b c d w x y z) h
  | csLeaESI a b c d xs => exact aux _ xs _ (.csLeaESI a b c d) h
  | leaESIsib v xs => exact aux _ xs _ (.leaESIsib v) h
  | leaESI v xs => exact aux _ xs _ (.leaESI v) h
  | leaEDX v xs => exact aux _ xs _ (.leaEDX v) h
  | sibEAX xs => exact aux _ xs _ (.sibEAX) h
  | addEAXi8 v xs => exact aux _ xs _ (.addEAXi8 v) h
  | subEDXi8 v xs => exact aux _ xs _ (.subEDXi8 v) h
  | testEAX xs => exact aux _ xs _ (.testEAX) h
  | testDL v xs => exact aux _ xs _ (.testDL v) h
  | copyEAX xs => exact aux _ xs _ (.copyEAX) h
  | decEDX xs => exact aux _ xs _ (.decEDX) h
  | incEAX xs => exact aux _ xs _ (.incEAX) h
  | sibIndex xs => exact aux _ xs _ (.sibIndex) h
  | leaECX d xs => exact aux _ xs _ (.leaECX d) h
  | nearCall a b c d xs => exact aux _ xs _ (.nearCall a b c d) h
  | divPop xs => exact aux _ xs _ (.divPop) h
  | testEDX xs => exact aux _ xs _ .testEDX h
  | storeEDX xs => exact aux _ xs _ .storeEDX h
  | nop xs => exact aux _ xs _ .nop h
  | ret xs => exact aux _ xs _ .ret h
  | addESPi8 v xs => exact aux _ xs _ (.addESPi8 v) h
  | jp d xs => exact aux _ xs _ (.jp d) h
  | testAH v xs => exact aux _ xs _ (.testAH v) h
  | xorAL xs => exact aux _ xs _ .xorAL h
  | jmp d xs => exact aux _ xs _ (.jmp d) h
  | jz d xs => exact aux _ xs _ (.jz d) h
  | jnz d xs => exact aux _ xs _ (.jnz d) h
end Ax86

namespace Ax86
/-- The three instruction forms of the vector block. Displacements are
    arbitrary, signed and scaled in bytes. No constructor calls the decoder. -/
inductive FPEncoding : List Word8 → Packet → Prop where
  | load (b) : FPEncoding [0xd9,0x40,b]
      ⟨.fp (.load {base := some .eax, displacement := BitVec.ofInt 32 (signedByte b)}),3⟩
  | store (b) : FPEncoding [0xd9,0x58,b]
      ⟨.fp (.store {base := some .eax, displacement := BitVec.ofInt 32 (signedByte b)} true),3⟩
  | mul : FPEncoding [0xd8,0xc9] ⟨.fp (.reg .mul 1 false),2⟩
  | fstp1 : FPEncoding [0xdd,0xd9] ⟨.fp (.storeRegPop 1),2⟩
  | loadESP (d : Word8) : FPEncoding [0xd9,0x44,0x24,d]
      ⟨.fp (.load {base := some .esp, displacement := BitVec.ofInt 32 (signedByte d)}),4⟩
  | storeESP (d : Word8) : FPEncoding [0xd9,0x5c,0x24,d]
      ⟨.fp (.store {base := some .esp, displacement := BitVec.ofInt 32 (signedByte d)} true),4⟩
  | mulESP (d : Word8) : FPEncoding [0xd8,0x4c,0x24,d]
      ⟨.fp (.mem .mul {base := some .esp, displacement := BitVec.ofInt 32 (signedByte d)}),4⟩
  | addESP (d : Word8) : FPEncoding [0xd8,0x44,0x24,d]
      ⟨.fp (.mem .add {base := some .esp, displacement := BitVec.ofInt 32 (signedByte d)}),4⟩
  | compESP (d : Word8) : FPEncoding [0xd8,0x5c,0x24,d]
      ⟨.fp (.compareMem {base := some .esp, displacement := BitVec.ofInt 32 (signedByte d)} true),4⟩
  | fcom1 : FPEncoding [0xd8,0xd1] ⟨.fp (.compareReg 1 false),2⟩
  | fabs : FPEncoding [0xd9,0xe1] ⟨.fp (.sign true),2⟩
  | fnstsw : FPEncoding [0xdf,0xe0] ⟨.fp (.saveSW none),2⟩
  | fld1 : FPEncoding [0xd9,0xe8] ⟨.fp (.constant true),2⟩
  | fldz : FPEncoding [0xd9,0xee] ⟨.fp (.constant false),2⟩
  | fsubrp1 : FPEncoding [0xde,0xe1] ⟨.fp (.reg .subr 1 true),2⟩
  | fmulp1 : FPEncoding [0xde,0xc9] ⟨.fp (.reg .mul 1 true),2⟩
  | fmul64abs (a b c d : Word8) : FPEncoding [0xdc,0x0d,a,b,c,d]
      ⟨.fp (.memDouble .mul {displacement := littleEndian32 a b c d}),6⟩
  | fildESP (d : Word8) : FPEncoding [0xdb,0x44,0x24,d]
      ⟨.fp (.loadInt {base := some .esp, displacement := BitVec.ofInt 32 (signedByte d)}),4⟩

theorem FPEncoding.length_eq {xs p} (h : FPEncoding xs p) : p.length = xs.length := by
  cases h <;> rfl

theorem FPEncoding.decode {xs p} (h : FPEncoding xs p) (tail : List Word8) :
    decodePacket (xs ++ tail) = .ok (p, tail) := by
  have aux (a : Action) (code : List Word8)
      (hp : parseAction (code ++ tail) = .ok (a, tail)) :
      decodePacket (code ++ tail) = .ok (⟨a, code.length⟩, tail) := by
    unfold decodePacket
    rw [hp, List.length_append]
    change Except.ok (Packet.mk a (code.length + tail.length - tail.length), tail) = _
    rw [Nat.add_sub_cancel]
  cases h <;> try rw [disp8_bits]
  all_goals apply aux <;> rfl

theorem fp_decode_sound {bs p rest}
    (scope : (∃ b t, bs = 0xd9 :: 0x40 :: b :: t) ∨
             (∃ b t, bs = 0xd9 :: 0x58 :: b :: t) ∨ (∃ t, bs = 0xd8 :: 0xc9 :: t))
    (hd : decodePacket bs = .ok (p, rest)) :
    ∃ code, bs = code ++ rest ∧ FPEncoding code p ∧ p.length = code.length := by
  have aux (xs tail : List Word8) (q : Packet) (he : FPEncoding xs q)
      (h : decodePacket (xs ++ tail) = .ok (p, rest)) :
      ∃ code, xs ++ tail = code ++ rest ∧ FPEncoding code p ∧ p.length = code.length := by
    rw [he.decode] at h
    cases h
    exact ⟨_,rfl,he,he.length_eq⟩
  rcases scope with ⟨b,t,rfl⟩ | ⟨b,t,rfl⟩ | ⟨t,rfl⟩
  · exact aux _ t _ (.load b) hd
  · exact aux _ t _ (.store b) hd
  · exact aux _ t _ .mul hd
end Ax86
