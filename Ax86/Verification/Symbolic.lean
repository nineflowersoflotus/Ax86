import Ax86.Verification.Contracts

namespace Ax86.Symbolic
/-- Expressions refer to the initial machine, with partial memory reads. -/
inductive Term where
  | input (r : Reg32)
  | lit (x : Word32)
  | add (a b : Term)
  | load (addr : Term)
  deriving Repr

def Term.eval (s : State) : Term → Option Word32
  | .input r => some (s.regs.read r)
  | .lit x => some x
  | .add a b => do pure ((← a.eval s) + (← b.eval s))
  | .load a => do s.memory.read32 (← a.eval s)

inductive FlagTerm where
  | initial
  | add (a b : Term)
  | cmp (a b : Term)
  deriving Repr

def FlagTerm.eval (s : State) : FlagTerm → Option Flags
  | .initial => some s.flags
  | .add a b => do pure (addFlags (← a.eval s) (← b.eval s))
  | .cmp a b => do pure (subFlags (← a.eval s) (← b.eval s))

structure Store where
  regs : Reg32 → Term := Term.input
  flags : FlagTerm := .initial
  offset : Word32 := 0

/-- Read-only memory fragment. The length comes from the decoded instruction. -/
inductive Op where
  | mov (dst src : Reg32)
  | add (dst src : Reg32)
  | cmp (a b : Reg32)
  | load (dst base : Reg32) (disp : Word32)
  deriving Repr

structure Line where
  op : Op
  len : Nat
  deriving Repr

def Line.concrete (i : Line) : Operation :=
  match i.op with
  | .mov d r => .register ⟨.movReg d r, i.len⟩
  | .add d r => .register ⟨.alu .add d (.reg r), i.len⟩
  | .cmp a b => .register ⟨.alu .cmp a (.reg b), i.len⟩
  | .load d r k => .memory (.load d { base := some r, displacement := k }) i.len

def Store.put (σ : Store) (r : Reg32) (x : Term) : Store :=
  { σ with regs := fun q => if q = r then x else σ.regs q }

def advance (σ : Store) (i : Line) : Store :=
  let t := { σ with offset := σ.offset + BitVec.ofNat 32 i.len }
  match i.op with
  | .mov d r => t.put d (σ.regs r)
  | .add d r => { t.put d (.add (σ.regs d) (σ.regs r)) with flags := .add (σ.regs d) (σ.regs r) }
  | .cmp a b => { t with flags := .cmp (σ.regs a) (σ.regs b) }
  | .load d r k => t.put d (.load (.add (σ.regs r) (.lit k)))

def compile (code : List Line) (σ : Store := {}) := code.foldl advance σ

structure Models (s : State) (σ : Store) (t : State) : Prop where
  reg : ∀ r, (σ.regs r).eval s = some (t.regs.read r)
  flags : σ.flags.eval s = some t.flags
  ip : t.eip = s.eip + σ.offset
  mem : t.memory = s.memory

theorem initial (s : State) : Models s {} s :=
  ⟨fun _ => rfl, rfl, (BitVec.add_zero _).symm, rfl⟩

private theorem put_eval {s σ t} (h : Models s σ t) {x : Term} {v : Word32}
    (hx : x.eval s = some v) (d r : Reg32) :
    ((σ.put d x).regs r).eval s = some ((t.regs.write d v).read r) := by
  by_cases e : r = d
  · subst r; simpa [Store.put] using hx
  · simp [Store.put, e, read_write_other, h.reg]

/-- Explicit path obligation. A load through an unmapped address has no value. -/
def Readable (s : State) (σ : Store) (i : Line) : Prop :=
  match i.op with
  | .load _ r k => ∃ v, (Term.load (.add (σ.regs r) (.lit k))).eval s = some v
  | _ => True

theorem advance_sound {s σ t} (h : Models s σ t) (i : Line)
    (safe : Readable s σ i) :
    ∃ u, step i.concrete t = .ok u ∧ Models s (advance σ i) u := by
  have ip : t.eip + BitVec.ofNat 32 i.len = s.eip + (σ.offset + BitVec.ofNat 32 i.len) := by
    rw [h.ip, BitVec.add_assoc]
  obtain ⟨op,n⟩ := i
  cases op with
  | mov d r => exact ⟨_, rfl, put_eval h (h.reg r) d, h.flags, ip, h.mem⟩
  | add d r =>
    have hv : (Term.add (σ.regs d) (σ.regs r)).eval s =
        some (t.regs.read d + t.regs.read r) := by simp [Term.eval, h.reg]
    refine ⟨_, rfl, put_eval h hv d, ?_, ip, h.mem⟩
    change (FlagTerm.add (σ.regs d) (σ.regs r)).eval s = some (addFlags _ _)
    simp [FlagTerm.eval, h.reg]
  | cmp a b =>
    refine ⟨_, rfl, h.reg, ?_, ip, h.mem⟩
    change (FlagTerm.cmp (σ.regs a) (σ.regs b)).eval s = some (subFlags _ _)
    simp [FlagTerm.eval, h.reg]
  | load d r k =>
    obtain ⟨v, hv⟩ := safe
    have read : t.memory.read32 (t.regs.read r + k) = some v := by
      rw [h.mem]
      simpa [Term.eval, h.reg] using hv
    refine ⟨{ t.setReg d v with eip := t.eip + BitVec.ofNat 32 n },
      ?_, put_eval h hv d, h.flags, ip, h.mem⟩
    simp [Line.concrete, step, executeMemory, EffectiveAddress.eval, read, Except.bind, Bind.bind]
    rfl

/-- Preserve read obligations even if the loaded value is overwritten later. -/
def Obligations (s : State) : Store → List Line → Prop
  | _, [] => True
  | σ, i :: is => Readable s σ i ∧ Obligations s (advance σ i) is

theorem block_sound (s : State) (code : List Line) (σ : Store) (t : State)
    (h : Models s σ t) (safe : Obligations s σ code) :
    ∃ u, runChecked (code.map Line.concrete) t = .ok u ∧ Models s (compile code σ) u := by
  induction code generalizing σ t with
  | nil => exact ⟨t, rfl, h⟩
  | cons i is ih =>
    obtain ⟨v, hv, model⟩ := advance_sound h i safe.1
    obtain ⟨u, hu, final⟩ := ih _ _ model safe.2
    refine ⟨u, ?_, final⟩
    rw [List.map_cons, runChecked, hv]
    exact hu

theorem sound (s : State) (code : List Line) (safe : Obligations s {} code) :
    ∃ t, runChecked (code.map Line.concrete) s = .ok t ∧ Models s (compile code) t :=
  block_sound s code {} s (initial s) safe

structure Guard where
  flags : FlagTerm
  cc : BitVec 4
  deriving Repr

def Guard.eval (s : State) (g : Guard) : Option Bool := do
  condition (← g.flags.eval s) g.cc

def branch (σ : Store) (n : Nat) (delta : Word32) (taken : Bool) : Store :=
  let next := σ.offset + BitVec.ofNat 32 n
  { σ with offset := if taken then next + delta else next }

theorem branch_sound {s σ t} (h : Models s σ t) (cc : BitVec 4)
    (n : Nat) (d : Word32) (b : Bool) (hg : Guard.eval s ⟨σ.flags, cc⟩ = some b) :
    ∃ u, dispatch ⟨.branch cc d, n⟩ t = .ok u ∧ Models s (branch σ n d b) u := by
  have hc : condition t.flags cc = some b := by simpa [Guard.eval, h.flags] using hg
  simp only [dispatch, hc]
  refine ⟨_, rfl, h.reg, h.flags, ?_, h.mem⟩
  cases b <;> simp [branch, h.ip, BitVec.add_assoc]

macro "ax86_reads" : tactic =>
  `(tactic| simp [Obligations, Readable, advance, Store.put, Term.eval])
end Ax86.Symbolic

namespace Ax86.Symbolic
/-- A certificate only about the initial byte image and instruction boundaries.
    No claims about register values, successful execution, or memory reads. -/
def Layout (m : Memory) : Address → List Line → Prop
  | _, [] => True
  | pc, i :: rest => fetch m pc = .ok ⟨.linear i.concrete, i.len⟩ ∧
      Layout m (pc + BitVec.ofNat 32 i.len) rest

private theorem dispatch_line (i : Line) (t : State) :
    dispatch ⟨.linear i.concrete, i.len⟩ t = (step i.concrete t).mapError Fault.data := by
  obtain ⟨op,n⟩ := i
  cases op <;> rfl

theorem bytes_sound (s : State) (code : List Line) (σ : Store) (t : State)
    (h : Models s σ t) (safe : Obligations s σ code)
    (layout : Layout s.memory t.eip code) :
    ∃ u, runFuel code.length t = .ok u ∧ Models s (compile code σ) u := by
  induction code generalizing σ t with
  | nil => exact ⟨_, rfl, h⟩
  | cons i is ih =>
    obtain ⟨v, hv, model⟩ := advance_sound h i safe.1
    have next : tick t = .ok v := by
      unfold tick
      rw [h.mem, layout.1]
      change dispatch ⟨.linear i.concrete, i.len⟩ t = _
      rw [dispatch_line, hv]
      rfl
    have ip : v.eip = t.eip + BitVec.ofNat 32 i.len := by
      rw [model.ip, h.ip, BitVec.add_assoc]
      obtain ⟨op,n⟩ := i
      cases op <;> rfl
    obtain ⟨u, hu, final⟩ := ih _ _ model safe.2 (by rw [ip]; exact layout.2)
    exact ⟨u, by rw [List.length_cons, runFuel, next]; exact hu, final⟩
end Ax86.Symbolic
