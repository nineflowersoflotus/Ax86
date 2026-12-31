import Ax86.Binary.Stack
import Ax86.Binary.ModRM

namespace Ax86

/-- Unprefixed IA-32, default operand and address sizes both 32. -/
inductive Action where
  | linear (op : Operation)
  | lea (dst : Reg32) (addr : EffectiveAddress)
  | jump (delta : Word32)
  | branch (cc : BitVec 4) (delta : Word32)
  | call (delta : Word32)
  | ret (cleanup : Word16)
  | leave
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

private def parseAction : Parser32 Action := fun bytes => do
  let (op, bs) ← byteP bytes
  let k := op.toNat
  if k == 0xc3 then return (.ret 0, bs)
  if k == 0xc2 then
    let (l, rest) ← byteP bs
    let (h, tail) ← byteP rest
    return (.ret (h ++ l), tail)
  if k == 0xc9 then return (.leave, bs)
  if k == 0xe8 || k == 0xe9 || k == 0xeb then
    let (d, tail) ← if k == 0xeb then signedP bs else wordP bs
    return (if k == 0xe8 then .call d else .jump d, tail)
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
  | nop : Encoding [0x90] ⟨.linear (.register ⟨.nop, 1⟩), 1⟩
  | ret : Encoding [0xc3] ⟨.ret 0, 1⟩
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
  all_goals apply aux <;> rfl

/-- Scope is specified only by the leading bytes, with arbitrary trailing data. -/
inductive Covered : List Word8 → Prop where
  | nop (xs) : Covered (0x90 :: xs)
  | ret (xs) : Covered (0xc3 :: xs)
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
  | nop xs => exact aux _ xs _ .nop h
  | ret xs => exact aux _ xs _ .ret h
  | xorAL xs => exact aux _ xs _ .xorAL h
  | jmp d xs => exact aux _ xs _ (.jmp d) h
  | jz d xs => exact aux _ xs _ (.jz d) h
  | jnz d xs => exact aux _ xs _ (.jnz d) h
end Ax86
