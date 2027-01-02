import Ax86.Verification.Expressions

namespace Ax86.VC
/-- First-order arithmetic fragment. The environment is external so the
    same term can be replayed on symbolic or concrete register files. -/
inductive Term (n : Nat) where
  | lit (v : BitVec n)
  | reg (r : Reg32)
  | add (x y : Term n)
  | sub (x y : Term n)
  | mul (x y : Term n)
  | band (x y : Term n)
  | select (test yes no : Term n)
  deriving Repr, DecidableEq

namespace Term
variable {n : Nat}
def eval (ρ : Reg32 → BitVec n) : Term n → BitVec n
  | .lit v => v
  | .reg r => ρ r
  | .add x y => eval ρ x + eval ρ y
  | .sub x y => eval ρ x - eval ρ y
  | .mul x y => eval ρ x * eval ρ y
  | .band x y => eval ρ x &&& eval ρ y
  | .select c x y => if eval ρ c = 0 then eval ρ x else eval ρ y

def plus : Term n → Term n → Term n
  | .lit x, .lit y => .lit (x+y)
  | x, .lit y => if y = 0 then x else .add x (.lit y)
  | x, y => .add x y

theorem plus_ok (ρ : Reg32 → BitVec n) (x y : Term n) :
    eval ρ (plus x y) = eval ρ x + eval ρ y := by
  unfold plus
  split <;> simp [eval]
  split <;> simp_all [eval]

def norm : Term n → Term n
  | .add x y => plus x.norm y.norm
  | .sub x y => if x = y then .lit 0 else .sub x.norm y.norm
  | .mul x y => .mul x.norm y.norm
  | .band x y => if x = y then x.norm else .band x.norm y.norm
  | .select c x y => if x = y then x.norm else .select c.norm x.norm y.norm
  | x => x

@[simp] theorem norm_ok (ρ : Reg32 → BitVec n) (x : Term n) :
    eval ρ x.norm = eval ρ x := by
  induction x <;> simp [norm,eval,plus_ok, *] <;> split <;> simp_all [eval]

def lower (x : Term 32) : Expr.BV 32 := .map (fun s => x.norm.eval s.regs) .input

theorem lower_ok (s : State) (x : Term 32) :
    Expr.eval s x.lower = x.eval s.regs := norm_ok _ _

end Term

/-- Normalize the value, retaining carry as a separate architectural effect. -/
inductive Delta where
  | inc | dec | add (v : Word32) | sub (v : Word32)

namespace Delta
def instr (r : Reg32) : Delta → Instruction
  | .inc => .unary .inc r
  | .dec => .unary .dec r
  | .add x => .alu .add r (.imm x)
  | .sub x => .alu .sub r (.imm x)

def term (r : Reg32) : Delta → Term 32
  | .inc => .add (.reg r) (.lit 1)
  | .dec => .sub (.reg r) (.lit 1)
  | .add x => .add (.reg r) (.lit x)
  | .sub x => .sub (.reg r) (.lit x)

def flags (s : State) (r : Reg32) : Delta → Flags
  | .inc => {addFlags (s.regs r) 1 with cf := s.flags.cf}
  | .dec => {subFlags (s.regs r) 1 with cf := s.flags.cf}
  | .add x => addFlags (s.regs r) x
  | .sub x => subFlags (s.regs r) x

theorem exactStep (s : State) (r : Reg32) (op : Delta) (n : Nat) :
    dispatch ⟨.linear (.register ⟨op.instr r,n⟩),n⟩ s =
      .ok {s.setReg r (Expr.eval s (op.term r).lower) with
        flags := op.flags s r, eip := advanceIP s n} := by
  simp only [Term.lower_ok]
  cases op <;> rfl

end Delta
end Ax86.VC
