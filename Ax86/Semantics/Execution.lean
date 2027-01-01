import Ax86.ISA.Instruction
import Ax86.Semantics.Arithmetic
namespace Ax86
/-- Logical operations clear CF and OF and leave AF undefined. -/
def logicalFlags (z : Word32) : Flags :=
  { cf := some false, ofl := some false, af := none, pf := some (parity8 z),
    sf := some (sign32 z), zf := some (z == 0) }

def byteLogicFlags (v : Word8) : Flags :=
  { logicalFlags (v.zeroExtend 32) with sf := some v.msb }

def evalALU (op : ALU) (dst : Reg32) (src : Source32) (s : State) : State :=
  let a := s.regs.read dst
  let b := match src with
    | .reg r => s.regs.read r
    | .imm v => v
  let logic := fun z => { s.setReg dst z with flags := logicalFlags z }
  match op with
  | .add => { s.setReg dst (a + b) with flags := addFlags a b }
  | .sub => { s.setReg dst (a - b) with flags := subFlags a b }
  | .cmp => { s with flags := subFlags a b }
  | .band => logic (a &&& b)
  | .bor => logic (a ||| b)
  | .bxor => logic (a ^^^ b)
  | .test => { s with flags := logicalFlags (a &&& b) }

def evalUnary (op : Unary32) (dst : Reg32) (s : State) : State :=
  let a := s.regs.read dst
  match op with
  | .inc => { s.setReg dst (a + 1) with flags := { addFlags a 1 with cf := s.flags.cf } }
  | .dec => { s.setReg dst (a - 1) with flags := { subFlags a 1 with cf := s.flags.cf } }
  | .neg => { s.setReg dst (0 - a) with flags := subFlags 0 a }
  | .bnot => s.setReg dst (~~~a)

def execute (d : Decoded) (s : State) : State :=
  let next := match d.instruction with
    | .movImm dst v => s.setReg dst v
    | .movReg dst src => s.setReg dst (s.regs.read src)
    | .addImm dst v => evalALU .add dst (.imm v) s
    | .subImm dst v => evalALU .sub dst (.imm v) s
    | .cmpImm dst v => evalALU .cmp dst (.imm v) s
    | .alu op dst src => evalALU op dst src s
    | .unary op dst => evalUnary op dst s
    | .movByte dst v => { s with regs := s.regs.write8 dst v }
    | .testByteImm dst v => { s with flags := byteLogicFlags (s.regs.read8 dst &&& v) }
    | .xorByte dst src =>
      let z := s.regs.read8 dst ^^^ s.regs.read8 src
      { s with regs := s.regs.write8 dst z, flags := byteLogicFlags z }
    | .extendByte signed dst src =>
      let b := s.regs.read8 src
      s.setReg dst (if signed then b.signExtend 32 else b.zeroExtend 32)
    | .nop => s
  { next with eip := s.eip + BitVec.ofNat 32 d.length }
def run : List Decoded → State → State
  | [], s => s
  | d :: ds, s => run ds (execute d s)
theorem run_append (a b : List Decoded) (s : State) :
    run (a ++ b) s = run b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons d ds ih => simp [run, ih]
end Ax86

namespace Ax86
theorem testByteImm_spec (s : State) (r : Reg8) (v : Word8) (n : Nat) :
    let t := execute ⟨.testByteImm r v,n⟩ s
    t.regs = s.regs ∧ t.memory = s.memory ∧ t.fpu = s.fpu ∧
    t.flags = byteLogicFlags (s.regs.read8 r &&& v) ∧
    t.eip = s.eip + BitVec.ofNat 32 n := ⟨rfl,rfl,rfl,rfl,rfl⟩
end Ax86
