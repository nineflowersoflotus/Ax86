import Ax86.Verification.X87.Field
namespace Ax86.X87

structure Pushed (f g : Stack) (v : Extended) (p : Nat) : Prop where
  cfg : Config g p
  cw : g.control = f.control
  top : g.status.top = f.status.top-1
  zero : g.st 0 = some v
  rest : ∀ i : Index, i ≠ 7 → g.st (1+i) = f.st i

theorem pushed {f g : Stack} {v p} (cfg : Config g p) (cw : g.control = f.control)
    (top : g.status.top = f.status.top-1) (zero : g.st 0 = some v)
    (frame : ∀ j, j ≠ g.status.top → g.slots j = f.slots j) : Pushed f g v p := by
  refine ⟨cfg,cw,top,zero,?_⟩
  intro i hi
  unfold Stack.st
  rw [top,show f.status.top-1+(1+i) = f.status.top+i by bv_decide (config := { enums := false })]
  apply frame
  rw [top]; bv_decide (config := { enums := false })

theorem dupStep {s : State} {p n v}
    (cfg : Config s.fpu p) (free : s.fpu.st 7 = none) (top : s.fpu.st 0 = some v)
    (hf : fetch s.memory s.eip = .ok ⟨.fp (.dup 0),n⟩) :
    ∃ f, tick s = .ok (next s f n) ∧ Pushed s.fpu f v p := by
  have emp : s.fpu.slots (s.fpu.status.top-1) = none := by
    rw [show s.fpu.status.top-1 = s.fpu.status.top+7 by bv_decide (config := { enums := false })]; exact free
  obtain ⟨g,hg⟩ : ∃ g, push s.fpu v = .ok g := by
    simp only [push,emp]; exact ⟨_,rfl⟩
  obtain ⟨a,b,c,d⟩ := push_spec hg
  refine ⟨g,?_,pushed ?_ c b a d⟩
  · have he : executeFP s (.dup 0) = .ok {s with fpu := g} := by
      simp only [Bool.false_eq_true,if_false,if_true,Bool.false_and,executeFP,cfg.ready.2,applyReg,operand,top,hg,Bind.bind,Except.bind,
        Except.mapError,Pure.pure,Except.pure]
    exact fpTick hf he
  · simp only [push,emp] at hg
    cases hg
    exact ⟨cfg.ready,cfg.pc,cfg.rc⟩

theorem mulPop {s : State} {p n} {x y : Extended} {u w : Dyadic} {v : Extended}
    (cfg : Config s.fpu p) (two : s.fpu.st 2 = some x)
    (zero : s.fpu.st 0 = some y) (hx : finite x = .ok u) (hy : finite y = .ok w)
    (hf : fetch s.memory s.eip = .ok ⟨.fp (.reg .mul 2 true),n⟩)
    (pack : asExtended (u.mul w) (quantize (u.mul w) p .nearestEven) p = .ok v) :
    ∃ g, tick s = .ok (next s g n) ∧ Config g p ∧ g.control = s.fpu.control ∧
      g.status.top = s.fpu.status.top+1 ∧ g.st 0 = s.fpu.st 1 ∧ g.st 1 = some v := by
  let q := quantize (u.mul w) p .nearestEven
  let a := s.fpu.put 2 v
  let g := dropTop (roundedStatus a q)
  have hc : calculate s.fpu .mul 2 y true = .ok g := by
    simp only [calculate,operand,two,Bind.bind,Except.bind,hx,
      hy,cfg.pc,cfg.rc]
    rw [pack]
    simp only [Except.bind,finish_ready _ _ (put_ready _ _ _ cfg.ready),Pure.pure,Except.pure]
    rfl
  have he : executeFP s (.reg .mul 2 true) = .ok {s with fpu := g} := by
    simp only [Bool.false_eq_true,if_false,if_true,Bool.false_and,executeFP,cfg.ready.2,applyReg,operand,zero,hc,Bind.bind,Except.bind,
      Except.mapError,Pure.pure,Except.pure]
  refine ⟨g,fpTick hf he,⟨rounded_ready a q cfg.ready,cfg.pc,cfg.rc⟩,rfl,rfl,?_,?_⟩
  · unfold g
    rw [pop_index _ _ (by decide),rounded_st]
    have ne : s.fpu.status.top+1 ≠ s.fpu.status.top+2 := by bv_decide (config := { enums := false })
    simp [a,Stack.st,Stack.put,ne]
  · unfold g
    rw [pop_index _ _ (by decide),rounded_st]
    exact st_put _ 2 v

theorem exchangeStep {s : State} {p n a b}
    (cfg : Config s.fpu p) (zero : s.fpu.st 0 = some a) (one : s.fpu.st 1 = some b)
    (hf : fetch s.memory s.eip = .ok ⟨.fp (.exchange 1),n⟩) :
    ∃ g, tick s = .ok (next s g n) ∧ Config g p ∧ g.control = s.fpu.control ∧
      g.status.top = s.fpu.status.top ∧ g.st 0 = some b ∧ g.st 1 = some a := by
  let f := (s.fpu.put 0 b).put 1 a
  let g := roundedStatus f ⟨0,0,false,false⟩
  have he : executeFP s (.exchange 1) = .ok {s with fpu := g} := by
    simp only [Bool.false_eq_true,if_false,if_true,Bool.false_and,executeFP,cfg.ready.2,applyReg,operand,zero,one,finish,Bind.bind,Except.bind,
      Except.mapError,Pure.pure,Except.pure,g,roundedStatus,f]
  refine ⟨g,fpTick hf he,⟨rounded_ready f ⟨0,0,false,false⟩ cfg.ready,cfg.pc,cfg.rc⟩,rfl,rfl,?_,st_put _ 1 a⟩
  have ne : s.fpu.status.top ≠ s.fpu.status.top+1 := by bv_decide (config := { enums := false })
  simp [g,roundedStatus,f,Stack.st,Stack.put,ne]
end Ax86.X87
