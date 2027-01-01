import Ax86.Verification.X87.StackSteps
namespace Ax86.X87

/-- A normal-range rounding certificate, computed independently of machine state. -/
structure Product (l r w : Word32) (p : Nat) : Prop where
  left : Normal32 l
  right : Normal32 r
  range : Range (opD .mul l r) p
  pack : asSingle (intermediate (opD .mul l r) p) (storeQ (opD .mul l r) p) = .ok w

theorem Product.bits {l r w p} (h : Product l r w p) :
    binary32 w = .finite (resultD (opD .mul l r) p) := by
  obtain ⟨_,_,_,_,hw,hd⟩ := h.range.pack
  rw [h.pack] at hw
  cases hw
  exact hd

theorem poppedFree (f : Stack) : (dropTop f).st 7 = none := by
  unfold Stack.st dropTop
  simp only [show f.status.top+1+7 = f.status.top by bv_decide (config := { enums := false }),if_true]

theorem storePop {s : State} {dst : EffectiveAddress} {v d p w m k}
    (cfg : Config s.fpu p) (top : s.fpu.st 0 = some v) (fin : finite v = .ok d)
    (pack : asSingle d (quantize d 24 .nearestEven) = .ok w)
    (store : fetch s.memory s.eip = .ok ⟨.fp (.store dst true),k⟩)
    (hm : s.memory.write32 (dst.eval s) w = some m) :
    ∃ f, tick s = .ok {(next s f k) with memory := m} ∧
      Config f p ∧ f.control = s.fpu.control ∧ f.status.top = s.fpu.status.top+1 ∧
      f.st 7 = none ∧ f.st 0 = s.fpu.st 1 ∧ f.st 6 = s.fpu.st 7 := by
  have he := store_transfer s dst v d w m true cfg.ready top fin (by rw [cfg.rc]; exact pack) hm
  rw [cfg.rc] at he
  let q := quantize d 24 .nearestEven
  let a := roundedStatus s.fpu q
  exact ⟨dropTop a,fpTick store he,⟨rounded_ready _ q cfg.ready,cfg.pc,cfg.rc⟩,
    rfl,rfl,poppedFree a,pop_index a 0 (by decide),pop_index a 6 (by decide)⟩

theorem mulStore {s : State} {l r w p n k} {dst : EffectiveAddress} {m : Memory}
    (cfg : Config s.fpu p) (top : s.fpu.st 0 = some (loaded32 l))
    (h : Product l r w p)
    (source : (∃ a : EffectiveAddress, s.memory.read32 (a.eval s) = some r ∧
        fetch s.memory s.eip = .ok ⟨.fp (.mem .mul a),n⟩) ∨
      (s.fpu.st 1 = some (loaded32 r) ∧ fetch s.memory s.eip = .ok ⟨.fp (.reg .mul 1 false),n⟩))
    (store : fetch s.memory (s.eip+BitVec.ofNat 32 n) = .ok ⟨.fp (.store dst true),k⟩)
    (hm : s.memory.write32 (dst.eval s) w = some m) :
    ∃ f, runFuel 2 s = .ok {(next (next s f n) f k) with memory := m} ∧
      Config f p ∧ f.control = s.fpu.control ∧ f.status.top = s.fpu.status.top+1 ∧
      f.st 7 = none ∧ f.st 0 = s.fpu.st 1 := by
  obtain ⟨v,hv,hfin⟩ := extended_normal h.range.ext
  change finite v = .ok (intermediate (opD .mul l r) p) at hfin
  have hc := calculate_top s.fpu .mul _ _ v _ _ p top (normal_load h.left).2
    (normal_load h.right).2 cfg.pc cfg.ready (by rw [cfg.rc]; exact hv)
  let q := quantize (opD .mul l r) p .nearestEven
  let g := roundedTop s.fpu v q
  let t := next s g n
  rw [cfg.rc] at hc
  have ht : tick s = .ok t := by
    rcases source with ⟨a,read,hf⟩ | ⟨one,hf⟩
    · exact fpTick hf (mem_transfer s a .mul _ _ cfg.ready
        (readSingle_of s a _ _ read (normal_load h.right).1) hc)
    · have he : executeFP s (.reg .mul 1 false) = .ok {s with fpu := g} := by
        simp only [Bool.false_eq_true,if_false,if_true,Bool.false_and,executeFP,cfg.ready.2,
          applyReg,operand,one,hc,Bind.bind,Except.bind,Except.mapError,Pure.pure,Except.pure]
        <;> rfl
      exact fpTick hf he
  have rg : Ready g := roundedTop_ready _ _ _ cfg.ready
  have ct : Config t.fpu p := ⟨rg,cfg.pc,cfg.rc⟩
  obtain ⟨f,ht2,cf,cw,tf,ef,zf,_⟩ := storePop (s := t) ct (roundedTop_st s.fpu v q) hfin h.pack store hm
  refine ⟨f,?_,cf,cw,tf,ef,zf.trans (roundedTop_frame s.fpu v q 1 (by decide))⟩
  rw [runFuel,ht]
  change runFuel 1 t = _
  rw [runFuel,ht2]
  rfl
end Ax86.X87
