import Ax86.Verification.Block

namespace Ax86.X87

/-- Architectural subset: all precision exceptions masked, no pending exception.
    Other exceptions are still checked by the finite operand and packing guards. -/
def Ready (f : Stack) : Prop :=
  f.control.getLsbD 5 = true ∧ f.status.low.getLsbD 7 = false

def roundedStatus (f : Stack) (q : Quantized) : Stack :=
  { f with status := { f.status with
      low := f.status.low ||| (if q.inexact then 32 else 0)
      c0 := none
      c1 := some q.increased
      c2 := none
      c3 := none } }

theorem finish_ready (f : Stack) (q : Quantized)
    (h : Ready f) : finish f q.inexact q.increased = .ok (roundedStatus f q) := by
  simp [finish, roundedStatus, h.1]

theorem rounded_ready (f : Stack) (q : Quantized) (h : Ready f) :
    Ready (roundedStatus f q) := by
  refine ⟨h.1, ?_⟩
  change (f.status.low ||| (if q.inexact then 32 else 0)).getLsbD 7 = false
  have hbit : f.status.low[7] = false := h.2
  cases he : q.inexact <;> simp [he, BitVec.getLsbD_or, hbit]

theorem put_ready (f : Stack) (i : Index) (v : Extended) (h : Ready f) :
    Ready (f.put i v) := h

theorem rounded_st (f : Stack) (q : Quantized) (i : Index) :
    (roundedStatus f q).st i = f.st i := rfl

def roundedTop (f : Stack) (v : Extended) (q : Quantized) : Stack :=
  roundedStatus (f.put 0 v) q

theorem roundedTop_st (f : Stack) (v : Extended) (q : Quantized) :
    (roundedTop f v q).st 0 = some v := st_put f 0 v

theorem roundedTop_ready (f : Stack) (v : Extended) (q : Quantized) (h : Ready f) :
    Ready (roundedTop f v q) := rounded_ready _ _ (put_ready _ _ _ h)

/-- Pure numerical transfer, independent of registers, memory and instruction decoding. -/
def exactOp (op : MathOp) (a b : Dyadic) (rc : Rounding) : Dyadic :=
  match op with
  | .add => a.add b rc
  | .mul => a.mul b
  | .sub => a.add {b with neg := !b.neg} rc
  | .subr => b.add {a with neg := !a.neg} rc

theorem calculate_top (f : Stack) (op : MathOp) (x y v : Extended)
    (a b : Dyadic) (p : Nat)
    (hs : f.st 0 = some x) (hx : finite x = .ok a) (hy : finite y = .ok b)
    (hp : precision f.control = some p) (hr : Ready f)
    (hv : asExtended (exactOp op a b (rounding f.control))
      (quantize (exactOp op a b (rounding f.control)) p (rounding f.control)) p = .ok v) :
    calculate f op 0 y false =
      .ok (roundedTop f v (quantize (exactOp op a b (rounding f.control)) p (rounding f.control))) := by
  cases op <;> simp only [calculate, operand, hs, Bind.bind, Except.bind, hx, hy, hp, exactOp] at hv ⊢
  all_goals rw [hv]
  all_goals simp [finish_ready, put_ready _ _ _ hr, roundedTop, Pure.pure, Except.pure]

theorem mem_transfer (s : State) (a : EffectiveAddress) (op : MathOp)
    (y : Extended) (f : Stack)
    (ready : Ready s.fpu) (read : readSingle s a = .ok y)
    (hc : calculate s.fpu op 0 y false = .ok f) :
    executeFP s (.mem op a) = .ok {s with fpu := f} := by
  simp only [executeFP, ready.2, Bool.false_eq_true, if_false, read, hc, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]

theorem double_transfer (s : State) (a : EffectiveAddress) (op : MathOp)
    (y : Extended) (f : Stack)
    (ready : Ready s.fpu) (read : readDouble s a = .ok y)
    (hc : calculate s.fpu op 0 y false = .ok f) :
    executeFP s (.memDouble op a) = .ok {s with fpu := f} := by
  simp only [executeFP, ready.2, Bool.false_eq_true, if_false, read, hc, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]

theorem readSingle_of (s : State) (a : EffectiveAddress) (bits : Word32) (v : Extended)
    (hm : s.memory.read32 (a.eval s) = some bits) (hw : widen bits = .ok v) :
    readSingle s a = .ok v := by simp [readSingle, hm, hw]

theorem store_transfer (s : State) (a : EffectiveAddress) (x : Extended)
    (d : Dyadic) (w : Word32) (m : Memory) (pop : Bool)
    (hr : Ready s.fpu) (hs : s.fpu.st 0 = some x)
    (hd : finite x = .ok d)
    (hw : asSingle d (quantize d 24 (rounding s.fpu.control)) = .ok w)
    (hm : s.memory.write32 (a.eval s) w = some m) :
    executeFP s (.store a pop) = .ok { s with memory := m, fpu :=
      (if pop then dropTop (roundedStatus s.fpu (quantize d 24 (rounding s.fpu.control)))
      else roundedStatus s.fpu (quantize d 24 (rounding s.fpu.control))) } := by
  simp only [executeFP, hr.2, Bool.false_eq_true, if_false, operand, hs, hd, hw, hm, finish_ready _ _ hr,
    Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]

theorem roundedTop_frame (f : Stack) (v : Extended) (q : Quantized) (i : Index)
    (hi : i ≠ 0) : (roundedTop f v q).st i = f.st i := by
  have ne : f.status.top + i ≠ f.status.top + 0 := by
    intro e
    apply hi
    bv_decide
  change (if f.status.top + i = f.status.top + 0 then some v else f.slots (f.status.top + i)) = _
  rw [if_neg ne]
  rfl
end Ax86.X87
