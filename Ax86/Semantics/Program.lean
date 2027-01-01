import Ax86.Binary.Program
namespace Ax86

inductive Fault where
  | fetch (atPC : Address)
  | decode (err : DecodeError)
  | data (err : MemoryFault)
  | undefinedCondition (cc : BitVec 4)
  | tooLong
  | fpUnsupported (reason : X87.Limit)
  deriving Repr

/-- Exact OR on independent, partially known Booleans. -/
def flagOr : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- A missing input only blocks execution when it can change the decision. -/
def condition (f : Flags) (cc : BitVec 4) : Option Bool := do
  let positive ← match cc.toNat / 2 with
    | 0 => f.ofl
    | 1 => f.cf
    | 2 => f.zf
    | 3 => flagOr f.cf f.zf
    | 4 => f.sf
    | 5 => f.pf
    | 6 => do pure ((← f.sf) != (← f.ofl))
    | _ => flagOr f.zf (do pure ((← f.sf) != (← f.ofl)))
  return positive != (cc.toNat % 2 == 1)

/-- Incremental fetch avoids requiring bytes beyond the current instruction.
    As in Memory.read32, addresses are flat and modular. -/
private def gather (m : Memory) (pc : Address) (acc : List Word8) :
    Nat → Except Fault Packet
  | 0 => .error .tooLong
  | fuel + 1 =>
    match m pc with
    | none => .error (.fetch pc)
    | some b =>
      let bytes := acc ++ [b]
      match decodePacket bytes with
      | .ok (p, _) => .ok p
      | .error .truncated => gather m (pc + 1) bytes fuel
      | .error e => .error (.decode e)

def fetch (m : Memory) (pc : Address) := gather m pc [] 15

/-- Flat 32-bit stack, near transfers only, no segmentation or shadow stack. -/
def dispatch (p : Packet) (s : State) : Except Fault State :=
  let ip := s.eip + BitVec.ofNat 32 p.length
  let sp := s.regs.read .esp
  match p.action with
  -- Packet length is authoritative even for manually constructed packets.
  | .linear (.register d) => .ok (execute { d with length := p.length } s)
  | .linear (.memory i _) => (step (.memory i p.length) s).mapError Fault.data
  | .fp i =>
    match X87.executeFP s i with
    | .ok t => .ok { t with eip := ip }
    | .error (.read a) => .error (.data (.read a))
    | .error (.write a) => .error (.data (.write a))
    | .error (.unsupported why) => .error (.fpUnsupported why)
  | .lea dst a => .ok { s.setReg dst (a.eval s) with eip := ip }
  | .jump d => .ok { s with eip := ip + d }
  | .branch cc d =>
    match condition s.flags cc with
    | none => .error (.undefinedCondition cc)
    | some taken => .ok { s with eip := if taken then ip + d else ip }
  | .call d =>
    match s.memory.write32 (sp - 4) ip with
    | none => .error (.data (.write (sp - 4)))
    | some m => .ok { s.setReg .esp (sp - 4) with memory := m, eip := ip + d }
  | .ret n =>
    match s.memory.read32 sp with
    | none => .error (.data (.read sp))
    | some target => .ok { s.setReg .esp (sp + 4 + n.zeroExtend 32) with eip := target }
  | .leave =>
    let frame := s.setReg .esp (s.regs.read .ebp)
    (step (.memory (.pop .ebp) p.length) frame).mapError Fault.data

def tick (s : State) : Except Fault State := do
  let p ← fetch s.memory s.eip
  dispatch p s

/-- Execute exactly fuel instructions unless one faults. RET resumes at its target. -/
def runFuel : Nat → State → Except Fault State
  | 0, s => .ok s
  | n + 1, s => match tick s with
    | .error e => .error e
    | .ok t => runFuel n t
end Ax86

namespace Ax86
theorem fetch_one {m : Memory} {pc : Address} {b : Word8} {p : Packet}
    (hb : m pc = some b) (hd : decodePacket [b] = .ok (p, [])) :
    fetch m pc = .ok p := by
  unfold fetch
  rw [gather, hb]
  change (match decodePacket [b] with
    | .ok (q, _) => Except.ok q
    | .error .truncated => gather m (pc + 1) [b] 14
    | .error e => Except.error (Fault.decode e)) = _
  rw [hd]

theorem fetch_two {m : Memory} {pc : Address} {b c : Word8} {p : Packet}
    (hb : m pc = some b) (hc : m (pc + 1) = some c)
    (ht : decodePacket [b] = .error .truncated)
    (hd : decodePacket [b,c] = .ok (p, [])) : fetch m pc = .ok p := by
  unfold fetch
  simp only [gather, hb, hc, List.nil_append, List.cons_append, ht, hd]
end Ax86

namespace Ax86
theorem fp_advance {i n s t} (h : dispatch ⟨.fp i,n⟩ s = .ok t) :
    t.eip = s.eip + BitVec.ofNat 32 n := by
  simp only [dispatch] at h
  split at h <;> cases h
  rfl

theorem integer_preserves_fpu (d : Decoded) (s : State) :
    (execute d s).fpu = s.fpu := by
  obtain ⟨i,n⟩ := d
  cases i with
  | alu op dst src => cases op <;> rfl
  | unary op dst => cases op <;> rfl
  | _ => rfl
end Ax86

namespace Ax86
/-- Independent byte prefix checks: each nonfinal prefix is truncated, and
    the final prefix decodes the expected packet. -/
inductive FetchCertificate : List Word8 → List Word8 → Packet → Prop where
  | last {acc b p} (hd : decodePacket (acc ++ [b]) = .ok (p, [])) :
      FetchCertificate acc [b] p
  | more {acc b bs p} (hd : decodePacket (acc ++ [b]) = .error .truncated)
      (rest : FetchCertificate (acc ++ [b]) bs p) : FetchCertificate acc (b::bs) p

def BytesAt (m : Memory) (pc : Address) : List Word8 → Prop
  | [] => True
  | b :: bs => m pc = some b ∧ BytesAt m (pc+1) bs

theorem FetchCertificate.gather_ok {acc bs p} (h : FetchCertificate acc bs p)
    {m : Memory} {pc : Address} {n : Nat} (mem : BytesAt m pc bs)
    (len : bs.length ≤ n) : gather m pc acc n = .ok p := by
  induction h generalizing pc n with
  | last hd =>
    cases n with
    | zero => simp at len
    | succ n => simp only [gather, BytesAt] at *
                simp only [mem.1, hd]
  | more hd rest ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      obtain ⟨hb,hm⟩ := mem
      simp only [gather,hb,hd]
      exact ih hm (by simp at len; omega)

theorem FetchCertificate.fetch_ok {bs p} (h : FetchCertificate [] bs p)
    {m : Memory} {pc : Address} (mem : BytesAt m pc bs)
    (len : bs.length ≤ 15) : fetch m pc = .ok p :=
  h.gather_ok mem len
end Ax86
