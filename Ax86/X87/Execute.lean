import Ax86.X87.Exact
import Ax86.ISA.Addressing
import Ax86.Core.Memory

namespace Ax86.X87
abbrev Index := BitVec 3

def tag (v : Option Extended) : Nat :=
  match v with
  | none => 3
  | some x =>
    if x.exponent == 0 && x.significand == 0 then 1
    else if x.exponent == 0 || x.exponent == 32767 || !x.significand.msb then 2
    else 0

def tagWord (s : Stack) : Word16 :=
  BitVec.ofNat 16 ((List.range 8).foldl (fun w i =>
    w + tag (s.slots (BitVec.ofNat 3 i)) * 4^i) 0)

def Stack.put (s : Stack) (i : Index) (x : Extended) : Stack :=
  { s with slots := fun j => if j = s.status.top + i then some x else s.slots j }

def dropTop (s : Stack) : Stack :=
  { s with
    slots := fun i => if i = s.status.top then none else s.slots i
    status := { s.status with top := s.status.top + 1 } }

theorem st_put (s : Stack) (i : Index) (x : Extended) :
    (s.put i x).st i = some x := by simp [Stack.put, Stack.st]

theorem pop_index (s : Stack) (i : Index) (h : i ≠ 7) :
    (dropTop s).st i = s.st (1+i) := by
  have ne : s.status.top + 1 + i ≠ s.status.top := by
    intro eq
    have a := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at a
    have b := i.isLt
    have one : (1 : Index).toNat = 1 := rfl
    apply h
    apply BitVec.eq_of_toNat_eq
    change i.toNat = 7
    omega
  simp only [Stack.st, dropTop, if_neg ne]
  rw [BitVec.add_assoc]

def finish (s : Stack) (inexact increased : Bool) : Except Limit Stack :=
  if inexact && !s.control.getLsbD 5 then .error .unmaskedPrecision
  else .ok { s with status := { s.status with
    low := s.status.low ||| (if inexact then 32 else 0)
    c0 := none
    c1 := some increased
    c2 := none
    c3 := none } }

def operand (s : Stack) (i : Index) : Except Limit Extended :=
  match s.st i with
  | none => .error .empty
  | some x => .ok x

def finite (x : Extended) : Except Limit Dyadic :=
  if x.exponent == 0 && x.significand != 0 then .error .denormal
  else match x.value with
    | .finite v => .ok v
    | _ => .error .special

inductive MathOp where
  | add | mul | sub | subr
  deriving Repr

def calculate (s : Stack) (op : MathOp) (i : Index) (rhs : Extended)
    (pop : Bool) : Except Limit Stack := do
  let a ← finite (← operand s i)
  let b ← finite rhs
  let some p := precision s.control | throw .reservedPC
  let rc := rounding s.control
  let z := match op with
    | .add => a.add b rc
    | .mul => a.mul b
    | .sub => a.add { b with neg := !b.neg } rc
    | .subr => b.add { a with neg := !a.neg } rc
  let q := quantize z p rc
  let v ← asExtended z q p
  let t ← finish (s.put i v) q.inexact q.increased
  return if pop then dropTop t else t

/-- Exact ratio rounded once to p significant bits. The binade is found
    by comparing aligned leading bits before quotient/remainder rounding. -/
def divideQ (a b : Dyadic) (p : Nat) (rc : Rounding) : Quantized :=
  let i := leading a.mant a.mant
  let j := leading b.mant b.mant
  let k : Int := (i : Int) - j - (if a.mant * 2^j < b.mant * 2^i then 1 else 0)
  let shift : Int := p - 1 - k
  let n := a.mant * 2^shift.toNat
  let d := b.mant * 2^(-shift).toNat
  let z := rounded rc (a.neg != b.neg) (n/d) (n%d) d
  let carry := z == 2^p
  ⟨if carry then z/2 else z, a.exp-b.exp+k+(if carry then 1 else 0),
    n%d != 0,z != n/d⟩

def divide (s : Stack) (i : Index) (reverse pop : Bool) : Except Limit Stack := do
  let lhs ← finite (← operand s (if pop then i else 0))
  let rhs ← finite (← operand s (if pop then 0 else i))
  let a := if reverse then rhs else lhs
  let b := if reverse then lhs else rhs
  if b.mant == 0 then throw (if a.mant == 0 then .invalidDivision else .zeroDivisor)
  let some p := precision s.control | throw .reservedPC
  let q := divideQ a b p (rounding s.control)
  let dst := if pop then i else 0
  let t ← if a.mant == 0 then
      finish (s.put dst ⟨a.neg != b.neg,0,0⟩) false false
    else do
      if q.unbiased < -16382 || (q.unbiased == -16382 && q.increased &&
          q.significand == 2^(p-1)) then throw .tiny
      if q.unbiased > 16383 then throw .overflow
      let v : Extended := ⟨a.neg != b.neg,BitVec.ofInt 15 (q.unbiased+16383),
        BitVec.ofNat 64 (q.significand * 2^(64-p))⟩
      finish (s.put dst v) q.inexact q.increased
  return if pop then dropTop t else t

inductive Instr where
  | divReg (i : Index) (reverse pop : Bool)
  | load (a : EffectiveAddress)
  | loadDouble (a : EffectiveAddress)
  | loadInt (a : EffectiveAddress)
  | constant (one : Bool)
  | memDouble (op : MathOp) (a : EffectiveAddress)
  | store (a : EffectiveAddress) (pop : Bool)
  | mem (op : MathOp) (a : EffectiveAddress)
  | reg (op : MathOp) (i : Index) (pop : Bool)
  | storeRegPop (i : Index)
  | dup (i : Index)
  | exchange (i : Index)
  | loadCW (a : EffectiveAddress)
  | saveCW (a : EffectiveAddress)
  | saveSW (dest : Option EffectiveAddress)
  | compareMem (a : EffectiveAddress) (pop : Bool)
  | compareReg (i : Index) (pop : Bool)
  | sign (absolute : Bool)
  deriving Repr

inductive Failure where
  | read (a : Address)
  | write (a : Address)
  | unsupported (why : Limit)
  deriving Repr

def readSingle (s : State) (a : EffectiveAddress) : Except Failure Extended :=
  match s.memory.read32 (a.eval s) with
  | none => .error (.read (a.eval s))
  | some bits => match widen bits with
    | .ok v => .ok v
    | .error .subnormal => .error (.unsupported .denormal)
    | .error _ => .error (.unsupported .special)

def readDouble (s : State) (a : EffectiveAddress) : Except Failure Extended :=
  match s.memory.read64 (a.eval s) with
  | none => .error (.read (a.eval s))
  | some bits => match widen64 bits with
    | .ok v => .ok v
    | .error .subnormal => .error (.unsupported .denormal)
    | .error _ => .error (.unsupported .special)

def Status.word (s : Status) : Option Word16 := do
  let c0 ← s.c0
  let c1 ← s.c1
  let c2 ← s.c2
  let c3 ← s.c3
  return BitVec.ofNat 16 (s.low.toNat + 256*c0.toNat + 512*c1.toNat +
    1024*c2.toNat + 2048*s.top.toNat + 16384*c3.toNat + 32768*s.busy.toNat)

def compareFinite (s : Stack) (rhs : Extended) (pop : Bool) : Except Limit Stack := do
  let a ← finite (← operand s 0)
  let b ← finite rhs
  let e := commonExponent a b
  let x := a.align e
  let y := b.align e
  let t := { s with status := { s.status with
    c0 := some (decide (x < y))
    c1 := some false
    c2 := some false
    c3 := some (x == y) } }
  return if pop then dropTop t else t

def store16 (s : State) (a : Address) (w : Word16) : Except Failure State :=
  if (s.memory a).isSome && (s.memory (a+1)).isSome then
    .ok { s with memory := fun p =>
      if p = a then some (w.truncate 8)
      else if p = a+1 then some (w.extractLsb' 8 8)
      else s.memory p }
  else .error (.write a)

def applyReg (s : Stack) (i : Instr) : Except Limit Stack := do
  match i with
  | .divReg i rev pop => divide s i rev pop
  | .compareReg j pop => compareFinite s (← operand s j) pop
  | .storeRegPop j =>
    let a ← operand s 0
    let _ ← finite a
    return dropTop (← finish (s.put j a) false false)
  | .dup j => (push s (← operand s j)).mapError (fun _ => .full)
  | .exchange j =>
    let a ← operand s 0
    let b ← operand s j
    finish ((s.put 0 b).put j a) false false
  | .sign abs =>
    let x ← operand s 0
    finish (s.put 0 { x with sign := if abs then false else !x.sign }) false false
  | .reg op j pop =>
    if pop then calculate s op j (← operand s 0) true
    else calculate s op 0 (← operand s j) false
  | _ => throw .special

/-- No pending exception, x87 enabled, flat mapped memory. Unsupported paths
    give no successor, including unmasked PE and masked stack exceptions. -/
def executeFP (s : State) (i : Instr) : Except Failure State := do
  let f := s.fpu
  -- The no-wait forms do not check pending exceptions. An unknown status bit
  -- cannot be silently forced to zero when transferring status to integer state.
  if let .saveCW a := i then return ← store16 s (a.eval s) f.control
  if let .saveSW dest := i then
    let some w := f.status.word | throw (.unsupported .unknownStatus)
    match dest with
    | none => return { s with regs := s.regs.write16 .eax w }
    | some a => return ← store16 s (a.eval s) w
  if f.status.low.getLsbD 7 then throw (.unsupported .pending)
  match i with
  | .loadCW a =>
    let p := a.eval s
    let some lo := s.memory p | throw (.read p)
    let some hi := s.memory (p+1) | throw (.read p)
    let w := hi ++ lo
    -- Exclude reserved bits and newly unmasked pending exceptions.
    if w &&& 0xe0c0 != 0x40 then throw (.unsupported .reservedPC)
    if f.status.low &&& ~~~(w.truncate 8) &&& 63 != 0 then throw (.unsupported .pending)
    return { s with fpu := { f with control := w } }
  | .compareMem a pop =>
    let v ← readSingle s a
    let t ← (compareFinite f v pop).mapError Failure.unsupported
    return { s with fpu := t }
  | .store a pop =>
    let x ← (operand f 0 >>= finite).mapError Failure.unsupported
    let q := quantize x 24 (rounding f.control)
    let bits ← (asSingle x q).mapError Failure.unsupported
    let t ← (finish f q.inexact q.increased).mapError Failure.unsupported
    let some m := s.memory.write32 (a.eval s) bits | throw (.write (a.eval s))
    return { s with memory := m, fpu := if pop then dropTop t else t }
  | .load a =>
    let x ← readSingle s a
    let t ← (push f x).mapError (fun _ => Failure.unsupported .full)
    return { s with fpu := t }
  | .loadDouble a =>
    let x ← readDouble s a
    let t ← (push f x).mapError (fun _ => Failure.unsupported .full)
    return { s with fpu := t }
  | .loadInt a =>
    let some bits := s.memory.read32 (a.eval s) | throw (.read (a.eval s))
    let t ← (push f (fromInt32 bits)).mapError (fun _ => Failure.unsupported .full)
    return { s with fpu := t }
  | .constant one =>
    let x : Extended := if one then ⟨false,16383,0x8000000000000000⟩ else ⟨false,0,0⟩
    let t ← (push f x).mapError (fun _ => Failure.unsupported .full)
    return { s with fpu := t }
  | .memDouble op a =>
    let x ← readDouble s a
    let t ← (calculate f op 0 x false).mapError Failure.unsupported
    return { s with fpu := t }
  | .mem op a =>
    let x ← readSingle s a
    let t ← (calculate f op 0 x false).mapError Failure.unsupported
    return { s with fpu := t }
  | _ =>
    let t ← (applyReg f i).mapError Failure.unsupported
    return { s with fpu := t }
end Ax86.X87
