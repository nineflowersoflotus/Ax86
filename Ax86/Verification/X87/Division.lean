import Ax86.Verification.X87.Field
namespace Ax86.X87
def binade (a b : Dyadic) : Int :=
  let i := leading a.mant a.mant
  let j := leading b.mant b.mant
  (i : Int) - j - (if a.mant * 2^j < b.mant * 2^i then 1 else 0)

def quotientShift (a b : Dyadic) (p : Nat) : Int := (p : Int)-1-binade a b

theorem divideQ_grid (a b : Dyadic) (p : Nat) (hp : 0 < p) (hb : b.mant ≠ 0) :
    let sh := quotientShift a b p
    let n := a.mant * 2^sh.toNat
    let d := b.mant * 2^(-sh).toNat
    let q := divideQ a b p .nearestEven
    ∃ c : Nat, q.unbiased = a.exp-b.exp+binade a b+c ∧
      2 * (((q.significand * 2^c : Nat) : Int) * d - n).natAbs ≤ d := by
  let sh := quotientShift a b p
  let n := a.mant * 2^sh.toNat
  let d := b.mant * 2^(-sh).toNat
  let z := rounded .nearestEven (a.neg != b.neg) (n/d) (n%d) d
  have h := nearest_grid n d (Nat.mul_pos (Nat.pos_of_ne_zero hb) (Nat.pow_pos (by decide))) (a.neg != b.neg)
  have eq : (if z == 2^p then z/2 else z) * 2^(if z == 2^p then 1 else 0 : Nat) = z := by
    split
    · rename_i he
      rw [eq_of_beq he]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      rw [Nat.pow_succ]; simp
    · simp
  refine ⟨if z == 2^p then 1 else 0,?_,?_⟩
  · change a.exp-b.exp+binade a b + (if z == 2^p then 1 else 0 : Int) = _
    split <;> rfl
  · change 2 * ((((if z == 2^p then z/2 else z) * 2^(if z == 2^p then 1 else 0 : Nat) : Nat) : Int)*d-n).natAbs ≤ d
    rw [eq]
    exact h

theorem divReg_transfer {s : State} {i rev pop f}
    (r : Ready s.fpu) (h : divide s.fpu i rev pop = .ok f) :
    executeFP s (.divReg i rev pop) = .ok {s with fpu := f} := by
  simp only [executeFP,r.2,Bool.false_eq_true,if_false,applyReg,h,Bind.bind,Except.bind,
    Except.mapError,Pure.pure,Except.pure]
#print axioms divideQ_grid
end Ax86.X87
