import Ax86.X87.Exact

namespace Ax86.X87
/-- A finite value equals n * 2^exponent, expressed using exact integer
    alignment and cross multiplication. Zeros of either sign represent zero. -/
def gridValue (v : Value) (exponent n : Int) : Prop :=
  match v with
  | .finite d =>
    d.align (min d.exp exponent) =
      n * 2^(exponent - min d.exp exponent).toNat
  | _ => False

theorem gridValue_unique {v : Value} {e n m : Int}
    (hn : gridValue v e n) (hm : gridValue v e m) : n = m := by
  cases v with
  | finite d =>
    change d.align _ = n * _ at hn
    change d.align _ = m * _ at hm
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.pow_pos (by decide : (0 : Int) < 2))) (hn.symm.trans hm)
  | _ => contradiction

/-- An ideal gap larger than the sum of absolute error budgets preserves
    a strict inequality in the rounded machine values, on any common grid. -/
theorem strict_gap (idealF idealB actualF actualB : Int) (ef eb : Nat)
    (hf : (actualF-idealF).natAbs ≤ ef)
    (hb : (actualB-idealB).natAbs ≤ eb)
    (gap : idealF + ef + eb < idealB) : actualF < actualB := by omega
end Ax86.X87
