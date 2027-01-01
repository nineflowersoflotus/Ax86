import Ax86.Verification.Block
import Ax86.Semantics.Choices

namespace Ax86.VC

/-- Typed expressions over the original machine. Operators are Lean functions;
    the IR is internal to Lean and not a serialization format. -/
inductive Expr : Type → Type 1 where
  | source {α : Type} (f : State → α) : Expr α
  | lit {α : Type} (x : α) : Expr α
  | map {α β : Type} (f : α → β) (x : Expr α) : Expr β
  | zip {α β γ : Type} (f : α → β → γ) (x : Expr α) (y : Expr β) : Expr γ
  | mux {α : Type} (b : Expr Bool) (x y : Expr α) : Expr α

namespace Expr
variable {α β : Type}
def input : Expr State := .source id
def eval {α : Type} (s : State) : Expr α → α
  | .source f => f s
  | .lit x => x
  | .map f x => f (eval s x)
  | .zip f x y => f (eval s x) (eval s y)
  | .mux b x y => if eval s b then eval s x else eval s y

def subst {α : Type} (t : Expr State) : Expr α → Expr α
  | .source f => .map f t
  | .lit x => .lit x
  | .map f x => .map f (subst t x)
  | .zip f x y => .zip f (subst t x) (subst t y)
  | .mux b x y => .mux (subst t b) (subst t x) (subst t y)

@[simp] theorem eval_subst (s : State) (t : Expr State) (x : Expr α) :
    eval s (subst t x) = eval (eval s t) x := by
  induction x <;> simp_all [subst,eval]

def select (b : Expr Bool) (x y : Expr α) : Expr α :=
  match b with
  | .lit v => if v then x else y
  | _ => .mux b x y

@[simp] theorem eval_select (s : State) (b : Expr Bool) (x y : Expr α) :
    eval s (select b x y) = if eval s b then eval s x else eval s y := by
  cases b <;> simp [select,eval]; split <;> rfl

abbrev BV (n : Nat) := Expr (BitVec n)
def reg (r : Reg32) : BV 32 := .map (fun s => s.regs.read r) .input
def flags : Expr Flags := .map State.flags .input
def memory : Expr Memory := .map State.memory .input
def fp (i : X87.Index) : Expr (Option X87.Extended) := .map (fun s => s.fpu.st i) .input
def add {n} (x y : BV n) : BV n := .zip (· + ·) x y
def band {n} (x y : BV n) : BV n := .zip (· &&& ·) x y
def eqv {n} (x y : BV n) : Expr Bool := .zip (· == ·) x y
def addr (a : EffectiveAddress) : BV 32 := .map a.eval .input
def guard (cc : BitVec 4) := map (fun f => condition f cc) flags
def byte (m : Expr Memory) (a : BV 32) := zip (fun (mem : Memory) p => mem p) m a
def load (m : Expr Memory) (a : BV 32) := zip Memory.read32 m a
def store (m : Expr Memory) (a v : BV 32) := zip (fun (f : Word32 → Option Memory) x => f x) (zip Memory.write32 m a) v

theorem forward {s : State} {m : Expr Memory} {a v : BV 32} {n : Memory}
    (h : eval s (store m a v) = some n) :
    eval s (load (.lit n) a) = some (eval s v) :=
  Memory.read32_write32 (m := eval s m) h

/-- Overlap is handled byte by byte, including at the 32-bit wrap boundary. -/
def patched (m : Memory) (a v : Word32) : Memory := fun p =>
  if p = a then some (BitVec.ofNat 8 v.toNat)
  else if p = a+1 then some (BitVec.ofNat 8 (v.toNat / 256))
  else if p = a+2 then some (BitVec.ofNat 8 (v.toNat / 65536))
  else if p = a+3 then some (BitVec.ofNat 8 (v.toNat / 16777216))
  else m p

theorem overlap {s : State} {m : Expr Memory} {a v : BV 32} {n : Memory}
    (h : eval s (store m a v) = some n) (b : BV 32) :
    eval s (load (.lit n) b) =
      (patched (eval s m) (eval s a) (eval s v)).read32 (eval s b) := by
  change (eval s m).write32 (eval s a) (eval s v) = some n at h
  unfold Memory.write32 at h
  split at h <;> cases h
  rfl

end Expr

abbrev Effect := Expr (Except Fault State)

def advanceIP (s : State) (n : Nat) := s.eip + BitVec.ofNat 32 n

def write (a v : Expr.BV 32) (n : Nat) : Effect :=
  .zip (fun (s : State) out => match out with
    | some m => .ok {s with memory := m, eip := advanceIP s n}
    | none => .error (.data (.write (Expr.eval s a))))
    .input (Expr.store Expr.memory a v)

def read (r : Reg32) (a : Expr.BV 32) (n : Nat) : Effect :=
  .zip (fun (s : State) out => match out with
    | some v => .ok {s.setReg r v with eip := advanceIP s n}
    | none => .error (.data (.read (Expr.eval s a))))
    .input (Expr.load Expr.memory a)

def jumpIf (cc : BitVec 4) (d : Word32) (n : Nat) : Effect :=
  .zip (fun (s : State) b => match b with
    | none => .error (.undefinedCondition cc)
    | some taken => .ok {s with eip := if taken then advanceIP s n + d else advanceIP s n})
    .input (Expr.guard cc)

def popReturn (k : Word16) : Effect :=
  .zip (fun (s : State) out => match out with
    | none => .error (.data (.read (s.regs.read .esp)))
    | some pc => .ok {s.setReg .esp (s.regs.read .esp + 4 + k.zeroExtend 32) with eip := pc})
    .input (Expr.load Expr.memory (Expr.reg .esp))

/-- Specialized effects expose memory and guards. The remaining operations
    use the original dispatch function directly, including all its faults. -/
def lift (p : Packet) : Effect :=
  match p.action with
  | .linear (.memory (.store a r) _) => write (.addr a) (.reg r) p.length
  | .linear (.memory (.storeImm a v) _) => write (.addr a) (.lit v) p.length
  | .linear (.memory (.load r a) _) => read r (.addr a) p.length
  | .branch cc d => jumpIf cc d p.length
  | .ret k => popReturn k
  | _ => .map (dispatch p) .input

theorem lift_sound (p : Packet) (s : State) :
    Expr.eval s (lift p) = dispatch p s := by
  obtain ⟨a,n⟩ := p
  cases a with
  | linear op =>
    cases op with
    | register => rfl
    | memory i k =>
      cases i <;> first | rfl | (simp only [lift,write,read,Expr.eval,Expr.load,Expr.store,
        Expr.addr,Expr.reg,Expr.memory,Expr.input,id_eq,dispatch,step,executeMemory]; split <;> simp_all only <;> rfl)
  | _ => rfl

def Models (s : State) (σ : Expr State) (t : State) := Expr.eval s σ = t

theorem symbolic_step {s σ t} (h : Models s σ t) {p : Packet}
    (code : fetch t.memory t.eip = .ok p) :
    Expr.eval s (Expr.subst σ (lift p)) = tick t := by
  unfold Models at h
  rw [Expr.eval_subst,h,lift_sound,tick,code]
  rfl

#print axioms symbolic_step
end Ax86.VC
