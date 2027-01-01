import Ax86.Refinement.FloatingPoint.Normal
namespace Ax86

def Separate (a b : Address) := Memory.Away32 a b ∧ Memory.Away32 a (b+1) ∧
  Memory.Away32 a (b+2) ∧ Memory.Away32 a (b+3)

theorem Memory.field_frame {m n : Memory} {a b : Address} {w : Word32}
    (h : m.write32 a w = some n) (sep : Separate a b) : n.read32 b = m.read32 b := by
  have eq (p) (hp : Away32 a p) := write32_frame h hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  simp only [read32,eq b sep.1,eq (b+1) sep.2.1,eq (b+2) sep.2.2.1,eq (b+3) sep.2.2.2]

namespace X87
def opD (op : MathOp) (a b : Word32) :=
  exactOp op (decoded32 a) (decoded32 b) .nearestEven

def intermediate (x : Dyadic) (p : Nat) := expanded x (quantize x p .nearestEven) p
def storeQ (x : Dyadic) (p : Nat) := quantize (intermediate x p) 24 .nearestEven
def resultD (x : Dyadic) (p : Nat) : Dyadic :=
  ⟨(intermediate x p).neg,(storeQ x p).significand,(storeQ x p).unbiased-23⟩

structure Range (x : Dyadic) (p : Nat) : Prop where
  ext : ExtendedRange x (quantize x p .nearestEven) p
  single : SingleRange (intermediate x p) (storeQ x p)
  wide : p ≤ leading x.mant x.mant + 1

theorem Range.pack {x p} (h : Range x p) :
    ∃ v w, asExtended x (quantize x p .nearestEven) p = .ok v ∧
      finite v = .ok (intermediate x p) ∧
      asSingle (intermediate x p) (storeQ x p) = .ok w ∧
      binary32 w = .finite (resultD x p) := by
  obtain ⟨v,hv,hf⟩ := extended_normal h.ext
  obtain ⟨w,hw,hd⟩ := single_normal h.single
  exact ⟨v,w,hv,hf,hw,hd⟩

structure Config (f : Stack) (p : Nat) : Prop where
  ready : Ready f
  pc : precision f.control = some p
  rc : rounding f.control = .nearestEven

def next (s : State) (f : Stack) (n : Nat) : State :=
  {s with fpu := f, eip := s.eip + BitVec.ofNat 32 n}

theorem fpTick {s t : State} {i : Instr} {n : Nat}
    (hf : fetch s.memory s.eip = .ok ⟨.fp i,n⟩)
    (he : executeFP s i = .ok t) :
    tick s = .ok {t with eip := s.eip + BitVec.ofNat 32 n} := by
  apply tick_dispatch hf
  simp [dispatch,he]

theorem loadStep {s : State} {a : EffectiveAddress} {w : Word32} {p n : Nat}
    (cfg : Config s.fpu p) (free : s.fpu.slots (s.fpu.status.top-1) = none)
    (hf : fetch s.memory s.eip = .ok ⟨.fp (.load a),n⟩)
    (hr : s.memory.read32 (a.eval s) = some w) (hw : Normal32 w) :
    ∃ f, tick s = .ok (next s f n) ∧ Config f p ∧ f.st 0 = some (loaded32 w) ∧
      f.status.top = s.fpu.status.top-1 ∧ f.control = s.fpu.control ∧
      ∀ j, j ≠ f.status.top → f.slots j = s.fpu.slots j := by
  obtain ⟨f,hp⟩ : ∃ f, push s.fpu (loaded32 w) = .ok f := by
    simp only [push,free]; exact ⟨_,rfl⟩
  have h := push_spec hp
  refine ⟨f,?_,?_,h.1,h.2⟩
  · have he : executeFP s (.load a) = .ok {s with fpu := f} := by
      simp only [executeFP,cfg.ready.2,Bool.false_eq_true,if_false,
        readSingle_of s a w _ hr (normal_load hw).1,hp,Bind.bind,Except.bind,
        Except.mapError,Pure.pure,Except.pure]
    exact fpTick hf he
  · simp only [push,free] at hp
    cases hp
    exact ⟨cfg.ready,cfg.pc,cfg.rc⟩

set_option maxHeartbeats 120000
theorem arithmeticStore {s : State} {a dst : EffectiveAddress} {l r old : Word32}
    {op : MathOp} {p n k : Nat}
    (cfg : Config s.fpu p) (top : s.fpu.st 0 = some (loaded32 l))
    (hl : Normal32 l) (hr : Normal32 r)
    (read : s.memory.read32 (a.eval s) = some r)
    (mapped : s.memory.read32 (dst.eval s) = some old)
    (calcf : fetch s.memory s.eip = .ok ⟨.fp (.mem op a),n⟩)
    (store : fetch s.memory (s.eip+BitVec.ofNat 32 n) = .ok ⟨.fp (.store dst true),k⟩)
    (range : Range (opD op l r) p) :
    ∃ f m w, runFuel 2 s = .ok {(next (next s f n) f k) with memory := m} ∧
      s.memory.write32 (dst.eval s) w = some m ∧ binary32 w = .finite (resultD (opD op l r) p) ∧
      Config f p ∧ f.control = s.fpu.control ∧ f.status.top = s.fpu.status.top+1 ∧
      f.slots s.fpu.status.top = none ∧
      ∀ j, j ≠ s.fpu.status.top → f.slots j = s.fpu.slots j := by
  obtain ⟨v,w,hv,hfin,hw,hd⟩ := range.pack
  obtain ⟨m,hm⟩ := Memory.write32_exists mapped w
  have hc := calculate_top s.fpu op _ _ v _ _ p top (normal_load hl).2
    (normal_load hr).2 cfg.pc cfg.ready (by rw [cfg.rc]; exact hv)
  let q := quantize (opD op l r) p .nearestEven
  let g := roundedTop s.fpu v q
  let t := next s g n
  rw [cfg.rc] at hc
  have ht : tick s = .ok t := fpTick calcf (mem_transfer s a op _ _ cfg.ready
    (readSingle_of s a _ _ read (normal_load hr).1) hc)
  have rg : Ready g := roundedTop_ready _ _ _ cfg.ready
  have rc : rounding t.fpu.control = .nearestEven := cfg.rc
  have he := store_transfer t dst v _ w m true rg (roundedTop_st s.fpu v q) hfin
    (by rw [rc]; exact hw) hm
  rw [rc] at he
  let f := dropTop (roundedStatus g (storeQ (opD op l r) p))
  refine ⟨f,m,w,?_,hm,hd,⟨rounded_ready g (storeQ (opD op l r) p) rg,cfg.pc,cfg.rc⟩,rfl,rfl,?_,?_⟩
  · have ht2 := fpTick (s := t) store he
    simp only [runFuel,ht,ht2]
    rfl
  · unfold f dropTop
    exact if_pos rfl
  · intro j hj
    simp [f,dropTop,roundedStatus,g,roundedTop,Stack.put,hj]
end X87
end Ax86

namespace Ax86.X87
theorem triple {s : State} {src a dst : EffectiveAddress} {l r old : Word32}
    {op : MathOp} {p i n k : Nat}
    (cfg : Config s.fpu p) (free : s.fpu.slots (s.fpu.status.top-1) = none)
    (hl : Normal32 l) (hr : Normal32 r)
    (rl : s.memory.read32 (src.eval s) = some l)
    (rr : s.memory.read32 (a.eval s) = some r)
    (mapped : s.memory.read32 (dst.eval s) = some old)
    (load : fetch s.memory s.eip = .ok ⟨.fp (.load src),i⟩)
    (opFetch : fetch s.memory (s.eip+BitVec.ofNat 32 i) = .ok ⟨.fp (.mem op a),n⟩)
    (store : fetch s.memory (s.eip+BitVec.ofNat 32 i+BitVec.ofNat 32 n) = .ok ⟨.fp (.store dst true),k⟩)
    (range : Range (opD op l r) p) :
    ∃ f m w, runFuel 3 s = .ok {s with fpu := f, memory := m,  eip := s.eip+BitVec.ofNat 32 i+BitVec.ofNat 32 n+BitVec.ofNat 32 k} ∧
      s.memory.write32 (dst.eval s) w = some m ∧ binary32 w = .finite (resultD (opD op l r) p) ∧
      Config f p ∧ f.control = s.fpu.control ∧ f.status.top = s.fpu.status.top ∧
      f.slots = s.fpu.slots := by
  obtain ⟨g,hg,cg,tg,gt,gc,gfr⟩ := loadStep cfg free load rl hl
  obtain ⟨f,m,w,run,wr,hd,cf,fc,ft,empty,fr⟩ :=
    arithmeticStore (s := next s g i) (a := a) (dst := dst) cg tg hl hr rr mapped opFetch store range
  change f.status.top = g.status.top+1 at ft
  change f.slots g.status.top = none at empty
  refine ⟨f,m,w,?_,wr,hd,cf,fc.trans gc,?_,?_⟩
  · rw [runFuel,hg]; exact run
  · rw [ft,gt]; bv_decide (config := { enums := false })
  · funext j
    by_cases h : j = g.status.top
    · rw [h,empty,gt,free]
    · exact (fr j h).trans (gfr j h)
end Ax86.X87
