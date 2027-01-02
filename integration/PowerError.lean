import Ax86.CaseStudies.Bully.Runtime
import ImpulseError
import Ax86.CaseStudies.Bully.Power
import Ax86.CaseStudies.Bully.SharedScale

namespace Ax86.CaseStudies.Bully.Velocity.Power
open X87 Bully.Physics
noncomputable section

theorem exact_base (b : Bool) : realD (base b) =
    if b then (15938355:ℝ)/16777216 else 4152361/4194304 := by
  cases b <;> norm_num [base,mant,realD,signedMant,unitAt]

def ideal (b : Bool) (dt : Word32) := realD (base b) ^ value32 dt

/-- Contract still to be proved for the runtime implementation. No bound
    on the binary32 multiplier or on velocity is assumed here. -/
def Helper (s : State) (b : Bool) (dt : Word32) (fuel : Nat) (r : State) (d : Dyadic) (ε : ℝ) : Prop :=
  ∀ t : State, t.eip = 0x85cb70 → t.fpu.st 0 = some (loaded32 dt) →
    t.fpu.st 1 = some (coeff b) → t.memory.read32 (t.regs.read .esp) = some (pc b+17) →
    -- Restrict the contract to the concrete input state via the caller below.
    runFuel 3 s = .ok t → runFuel fuel t = .ok r ∧ |realD d - ideal b dt| ≤ ε

structure InlineTail (r : State) (n : Memory) (x y l : Word32) (p : Nat) : Prop where
  space : ∀ f, runFuel 3 r = .ok {r with fpu := f,memory := n,eip := 0x614fc1} →
    f.st 6 = none ∧ f.st 5 = none
  c0 : BytesAt n 0x614fc1 d0
  c1 : BytesAt n 0x614fc3 d1
  c2 : BytesAt n 0x614fc7 d2
  c3 : BytesAt n 0x614fc9 d3
  c4 : BytesAt n 0x614fcb d4
  c5 : BytesAt n 0x614fcd d5
  c6 : CodeAt n 0x614fcf d6 (bx.eval r)
  c7 : CodeAt n 0x614fd1 d7 (bx.eval r)
  c8 : CodeAt n 0x614fd4 d8 (bx.eval r)
  rx : n.read32 (bx.eval r) = some x
  ry : n.read32 (byField.eval r) = some y
  nx : Normal32 x
  ny : Normal32 y
  nl : Normal32 l
  ax : Range (opD .mul x l) p
  ay : Range (opD .mul l y) p

theorem returned_damping {dt r d ε l q m₁ n x y}
    (approx : |realD d - ideal true dt| ≤ ε)
    (ret : Returned r d l q m₁ n)
    (tail : InlineTail r n x y l q) (positive : 0 ≤ value32 l) :
    let D := ideal true dt
    let E := ε + budget d 24
    let R := radius (opD .mul x l) (opD .mul l y) q
    ∃ t z, runFuel 12 r = .ok t ∧
      represents t.memory (bx.eval r) (byField.eval r) z ∧
      |value32 l - D| ≤ E ∧ speed z ≤ (D + E) * speed (vec x y) + R ∧
      (R < (1-D-E)*speed (vec x y) → speed z < speed (vec x y)) := by
  obtain ⟨f,rf,cf,free,rl⟩ := power_store ret
  obtain ⟨free2,free3⟩ := tail.space f rf
  let u : State := {r with memory := n,fpu := f,eip := 0x614fc1}
  have dam : Damping u x y l q := ⟨rfl,cf,freeSlot free,free2,free3,tail.c0,tail.c1,
    tail.c2,tail.c3,tail.c4,tail.c5,tail.c6,tail.c7,tail.c8,tail.rx,tail.ry,rl,tail.nx,
    tail.ny,tail.nl,tail.ax,tail.ay⟩
  obtain ⟨t,_,z,rt,rep,_,_,_,_,bound,_⟩ := damping_contraction dam positive
  have err : |value32 l - ideal true dt| ≤ ε + budget d 24 := by
    rw [add_comm]
    exact (abs_sub_le _ (realD d) _).trans
      (add_le_add (stored_error ret.wide ret.normal ret.range ret.pack) approx)
  have up := sub_le_iff_le_add'.mp (abs_le.mp err).2
  have hz := bound.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right up (show 0 ≤ speed (vec x y) from Real.sqrt_nonneg _)) _)
  refine ⟨t,z,joinRun rf rt,rep,err,?_,?_⟩
  · exact hz
  · intro margin
    apply hz.trans_lt
    linarith only [margin]

theorem timestep_damping {s dt p m fuel r d ε l q m₁ n x y}
    (call : Call true s dt p m)
    (helper : Helper s true dt fuel r d ε)
    (ret : Returned r d l q m₁ n)
    (tail : InlineTail r n x y l q) (positive : 0 ≤ value32 l) :
    let D := ideal true dt
    let E := ε + budget d 24
    let R := radius (opD .mul x l) (opD .mul l y) q
    ∃ t z, runFuel ((3+fuel)+(3+9)) s = .ok t ∧
      represents t.memory (bx.eval r) (byField.eval r) z ∧
      |value32 l - D| ≤ E ∧ speed z ≤ (D + E) * speed (vec x y) + R ∧
      (R < (1-D-E)*speed (vec x y) → speed z < speed (vec x y)) := by
  obtain ⟨a,ra,ip,t0,t1,sp⟩ := power_call call
  obtain ⟨rr,approx⟩ := helper a ip t0 t1 sp ra
  obtain ⟨t,z,rt,hz⟩ := returned_damping approx ret tail positive
  exact ⟨t,z,joinRun (joinRun ra rr) rt,hz⟩

/-- Only the suffix beyond CMP/JZ is external. The selector is read
    in post-CALL memory, so possible stack aliasing is explicit. -/
def Suffix (s : State) (v dt : Word32) (fuel : Nat) (r : State) (d : Dyadic) (ε : ℝ) : Prop :=
  ∀ t : State, t.eip = route v → t.fpu.st 0 = some (loaded32 dt) →
    t.fpu.st 1 = some (coeff true) → t.memory.read32 (t.regs.read .esp) = some (pc true+17) →
    runFuel 5 s = .ok t → runFuel fuel t = .ok r ∧ |realD d - ideal true dt| ≤ ε

theorem routed_decay {s dt p m v fuel r d ε l q m₁ n x y}
    (call : Call true s dt p m) (gate : RuntimeInput m v)
    (suffix : Suffix s v dt fuel r d ε) (ret : Returned r d l q m₁ n)
    (tail : InlineTail r n x y l q) (positive : 0 ≤ value32 l)
    (time : 1 ≤ value32 dt) :
    let B := (15938355:ℝ)/16777216
    let E := ε + budget d 24
    let R := radius (opD .mul x l) (opD .mul l y) q
    ∃ t z, runFuel ((5+fuel)+12) s = .ok t ∧
      represents t.memory (bx.eval r) (byField.eval r) z ∧
      value32 l ≤ B + E ∧
      (R < (1-B-E)*speed (vec x y) → speed z < speed (vec x y)) := by
  obtain ⟨a,ra,ip,_,t0,t1,sp⟩ := runtime_entry call gate
  obtain ⟨rr,approx⟩ := suffix a ip t0 t1 sp ra
  obtain ⟨t,z,rt,rep,err,_,strict⟩ := returned_damping approx ret tail positive
  have bound : ideal true dt ≤ (15938355:ℝ)/16777216 := by
    simp only [ideal,exact_base,if_true]
    exact Real.rpow_le_self_of_le_one (by norm_num) (by norm_num) time
  refine ⟨t,z,joinRun (joinRun ra rr) rt,rep,?_,?_⟩
  · linarith only [(abs_le.mp err).2,bound]
  · intro gap
    apply strict
    exact gap.trans_le (mul_le_mul_of_nonneg_right (by linarith only [bound]) (Real.sqrt_nonneg _))

#print axioms routed_decay
#print axioms returned_damping
#print axioms timestep_damping
end
end Ax86.CaseStudies.Bully.Velocity.Power

namespace Ax86.CaseStudies.Bully.Velocity
open X87
noncomputable section

def scaledWord (m : Memory) (addr : Address) (x y : Word32) (p : ℕ) :=
  ∃ w d, m.read32 addr = some w ∧ binary32 w = .finite d ∧
    |realD d - value32 x * value32 y| ≤ error2 (opD .mul x y) p

theorem scaledWord_of_product {m : Memory} {addr x y p w} (hp : 24 ≤ p ∧ p ≤ 64)
    (read : m.read32 addr = some w) (prod : Product x y w p) :
    scaledWord m addr x y p := by
  have h := two_rounds prod.range hp
  have eq : realD (opD .mul x y) = value32 x * value32 y := real_mul _ _
  rw [eq] at h
  exact ⟨w,_,read,prod.bits,h⟩

theorem shared_refinement {s : State} {x y z l u v w p m n o target}
    (ip : s.eip = 0x88a480) (mov : BytesAt s.memory 0x88a480 [0x8b,0xc1])
    (h : ScaleBody (helperEntry s) x y z l u v w p m n o)
    (ret : BytesAt o 0x88a49e [0xc2,4,0]) (stack : o.read32 (s.regs.read .esp) = some target) :
    let a := s.regs.read .ecx
    ∃ t, runFuel 13 s = .ok t ∧ t.eip = target ∧ t.regs.read .eax = a ∧
      scaledWord t.memory a x l p ∧ scaledWord t.memory (a+4) y l p ∧
      scaledWord t.memory (a+8) l z p := by
  obtain ⟨f,r,_,_,rx,ry,rz⟩ := shared_execution ip mov h ret stack
  exact ⟨_,r,rfl,rfl,scaledWord_of_product h.cfg.bounds rx h.px,
    scaledWord_of_product h.cfg.bounds ry h.py,scaledWord_of_product h.cfg.bounds rz h.pz⟩
#print axioms shared_refinement
end
end Ax86.CaseStudies.Bully.Velocity
