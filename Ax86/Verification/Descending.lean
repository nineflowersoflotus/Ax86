import Ax86.Examples.Fill

namespace Ax86.VC.Descending
open Examples.Fill

/-- An image contract applies to every site that a continuation may use. -/
structure Code (sites : List Site) (s : State) (r : Region) : Prop where
  loaded : ∀ i ∈ sites, BytesAt s.memory i.pc i.bytes
  apart : ∀ i ∈ sites, Outside r i.pc i.bytes.length

structure Input (sites : List Site) (entry target : Address) (s : State) : Prop where
  ip : s.eip = entry
  code : Code sites s (array s)
  stack : s.memory.read32 (sp s) = some target
  size : rank s < 2^30
  mapped : ∀ i : Word32, i.toNat < rank s → ∃ v, s.memory.read32 (cell s i) = some v
  disjoint : ∀ p, word (sp s) p → ¬ array s p

/-- ABI-level result. EAX is caller-saved and may hold an unrolled index. -/
structure Output (s : State) (target : Address) (t : State) : Prop where
  returned : t.eip = target
  empty : count t = 0
  restored : sp t = sp s + 4
  preserved : ∀ r, r ≠ .eax → r ≠ .edx → r ≠ .esp → t.regs.read r = s.regs.read r
  fp : t.fpu = s.fpu
  result : ∀ i : Word32, i.toNat < rank s → t.memory.read32 (cell s i) = some i
  frame : Frame (array s) s.memory t.memory

/-- A frontier is independent of the live registers and loop layout. -/
structure Cells (s : State) (m : Memory) (n : Word32) : Prop where
  bound : n.toNat ≤ rank s
  cells : ∀ i : Word32, i.toNat < rank s →
    ∃ v, m.read32 (cell s i) = some v ∧ (n.toNat ≤ i.toNat → v = i)
  frame : Frame (array s) s.memory m

variable {sites : List Site} {entry target : Address} {s : State}
theorem Cells.put {m n} (h : Cells s m n) (sz : rank s < 2^30) (nz : n ≠ 0) :
    ∃ m', m.write32 (cell s (n-1)) (n-1) = some m' ∧ Cells s m' (n-1) := by
  let i := n-1
  have low : i.toNat < n.toNat := Nat.lt_of_succ_le (Nat.le_of_eq (decrease n nz))
  have bound := h.bound
  obtain ⟨_,read,_⟩ := h.cells i (by omega)
  obtain ⟨m',hw⟩ := Memory.write32_exists read i
  have fr := Frame.store hw
  refine ⟨m',hw,?_⟩
  change Cells s m' i
  refine ⟨by omega,?_,?_⟩
  · intro j hj
    by_cases eq : i = j
    · subst j; exact ⟨i,Memory.read32_write32 hw,fun _ => rfl⟩
    have lo : i < 0x40000000 := by change i.toNat < 1073741824; omega
    have lj : j < 0x40000000 := by change j.toNat < 1073741824; omega
    rw [fr.read (distinct s i j lo lj eq)]
    obtain ⟨v,hv,later⟩ := h.cells j hj
    have neq : i.toNat ≠ j.toNat := fun e => eq (BitVec.eq_of_toNat_eq e)
    have he : i.toNat + 1 = n.toNat := decrease n nz
    exact ⟨v,hv,fun ge => later (by omega)⟩
  · intro p hp
    rw [fr p (fun a => hp ⟨i,by omega,a⟩),h.frame p hp]

/-- The tracked flag may be forgotten at a join. -/
structure View (s t : State) (pc n d a : Word32) (z : Option Bool) : Prop where
  ip : t.eip = pc
  mem : Cells s t.memory n
  dx : t.regs.read .edx = d
  ax : t.regs.read .eax = a
  keep : ∀ r, r ≠ .eax → r ≠ .edx → t.regs.read r = s.regs.read r
  fp : t.fpu = s.fpu
  flag : ∀ b, z = some b → t.flags.zf = some b

def Goal (s : State) (target pc n d a : Word32) (z : Option Bool) :=
  ∀ t, View s t pc n d a z → Total (Output s target) t

theorem beginRun (h : Input sites entry target s)
    (k : Goal s target entry (count s) (count s) (s.regs.read .eax) none) :
    Total (Output s target) s := by
  refine k s ⟨h.ip,⟨Nat.le_refl _,?_,fun _ _ => rfl⟩,rfl,rfl,fun _ _ _ => rfl,rfl,by simp⟩
  intro i hi
  obtain ⟨v,hv⟩ := h.mapped i hi
  exact ⟨v,hv,by change rank s ≤ i.toNat → _; omega⟩

variable {t : State} {pc n d a : Word32} {z : Option Bool}
theorem View.atSite (v : View s t pc n d a z) (h : Input sites entry target s)
    {i : Site} (mem : i ∈ sites) (ip : pc = i.pc) (c : Option Choices) :
    fetch (prepare t c).memory (prepare t c).eip = .ok i.packet :=
  Site.fetch (s := t) (i := i) ⟨v.ip.trans ip,v.mem.frame.code (h.code.loaded i mem) (h.code.apart i mem)⟩

theorem one {Q t} (k : ∀ c, ∃ u, tick (prepare t c) = .ok u ∧ Total Q u) :
    Total Q t := by
  exact .step (fun c => Classical.choose (k c)) (fun c => (Classical.choose_spec (k c)).1)
    (fun c => (Classical.choose_spec (k c)).2)

theorem View.known (v : View s t pc n d a z) (c : Option Choices) :
    ∀ b, z = some b → (prepare t c).flags.zf = some b := by
  intro b hb
  cases c with
  | none => exact v.flag b hb
  | some x => simp [prepare,Flags.complete,v.flag b hb]

inductive Update where
  | testD | testA | oddD | leaPrev | copyA | decD | subD (v : Word32)
  | pad (scale : BitVec 2)

def Update.action (len : Nat) : Update → Action
  | .testD => .linear (.register ⟨.alu .test .edx (.reg .edx),len⟩)
  | .testA => .linear (.register ⟨.alu .test .eax (.reg .eax),len⟩)
  | .oddD => .linear (.register ⟨.testByteImm .dl 1,len⟩)
  | .leaPrev => .lea .eax {base := some .edx,displacement := 0xffffffff}
  | .copyA => .linear (.register ⟨.movReg .edx .eax,len⟩)
  | .decD => .linear (.register ⟨.unary .dec .edx,len⟩)
  | .subD x => .linear (.register ⟨.alu .sub .edx (.imm x),len⟩)
  | .pad k => .lea .esi {base := some .esi,scale := k}

def Update.dx (d a : Word32) : Update → Word32
  | .copyA => a
  | .decD => d-1
  | .subD x => d-x
  | _ => d

def Update.ax (d a : Word32) : Update → Word32
  | .leaPrev => d-1
  | _ => a

def Update.zf (d a : Word32) (z : Option Bool) : Update → Option Bool
  | .testD => some (d == 0)
  | .testA => some (a == 0)
  | .oddD => some ((d &&& 1) == 0)
  | .decD => some (d-1 == 0)
  | .subD x => some (d-x == 0)
  | _ => z

theorem updateStep (h : Input sites entry target s) (i : Site) (op : Update)
    (mem : i ∈ sites) (ip : pc = i.pc) (len : Nat)
    (kind : i.packet = ⟨op.action len,len⟩)
    (k : Goal s target (pc + BitVec.ofNat 32 len) n (op.dx d a) (op.ax d a) (op.zf d a z)) :
    Goal s target pc n d a z := by
  intro t v
  apply one
  intro c
  have hf := v.atSite h mem ip c
  rw [kind] at hf
  have known := v.known c
  have prev : d + 0xffffffff = d - 1 := by bv_decide
  have bit : ((d.extractLsb' 0 8).zeroExtend 32 &&& 1) = (d &&& 1) := by bv_decide (config := { enums := false })
  have vd : t.regs .edx = d := v.dx
  have va : t.regs .eax = a := v.ax
  cases op <;> refine ⟨_,tick_dispatch hf rfl,k _ ⟨?_,v.mem,?_,?_,?_,v.fp,?_⟩⟩
  all_goals first | exact known | skip
  all_goals simp [Update.action,Update.dx,Update.ax,Update.zf,execute,evalALU,evalUnary,
    State.setReg,EffectiveAddress.eval,prepare,v.ip,Registers.read8,Reg8.parent,Reg8.offset,
    Registers.read,Registers.write,logicalFlags,byteLogicFlags,subFlags,vd,va,prev,bit]
  all_goals try exact prev
  all_goals try exact congrArg (fun x : Word32 => x == 0) bit
  all_goals intro r hr hd; cases r <;> simp_all only [ne_eq,not_true_eq_false,if_true,if_false,
    reduceCtorEq,BitVec.zero_mul,BitVec.add_zero] <;> exact v.keep _ (by decide) (by decide)

theorem writeStep (h : Input sites entry target s) (i : Site) (useA : Bool)
    (mem : i ∈ sites) (ip : pc = i.pc) (len : Nat)
    (kind : i.packet = ⟨.linear (.memory (.store
        {base := some .ecx,index := some (if useA then .eax else .edx),scale := 2}
        (if useA then .eax else .edx)) len),len⟩)
    (nz : n ≠ 0) (eq : (if useA then a else d) = n-1)
    (k : Goal s target (pc + BitVec.ofNat 32 len) (n-1) d a z) :
    Goal s target pc n d a z := by
  intro t v
  obtain ⟨m,w,cells⟩ := v.mem.put h.size nz
  apply one
  intro c
  have hf := v.atSite h mem ip c
  rw [kind] at hf
  refine ⟨{prepare t c with memory := m, eip := pc + BitVec.ofNat 32 len},
    tick_dispatch hf ?_, k _ ⟨rfl,cells,v.dx,v.ax,v.keep,v.fp,v.known c⟩⟩
  have cx := v.keep .ecx (by decide) (by decide)
  cases useA <;> simp only [Bool.false_eq_true,if_false,if_true] at eq ⊢ <;>
    simp [dispatch,step,executeMemory,EffectiveAddress.eval,prepare,v.ip,v.ax,v.dx,cx,eq,
      cell,base,show (2:BitVec 2).toNat = 2 by rfl] at w ⊢ <;> rw [w] <;> rfl

theorem fork (h : Input sites entry target s) (i : Site) (je : Bool)
    (mem : i ∈ sites) (ip : pc = i.pc) (len : Nat) (off : Word32)
    (kind : i.packet = ⟨.branch (if je then 4 else 5) off,len⟩)
    {b : Bool} (known : z = some b)
    (yes : b = je → Goal s target (pc + BitVec.ofNat 32 len + off) n d a z)
    (no : b ≠ je → Goal s target (pc + BitVec.ofNat 32 len) n d a z) :
    Goal s target pc n d a z := by
  intro t v
  apply one
  intro c
  have hf := v.atSite h mem ip c
  rw [kind] at hf
  have fl := v.known c b known
  have cond : condition (prepare t c).flags (if je then 4 else 5) = some (b == je) := by
    cases je <;> cases b <;> simp [condition,fl] <;> rfl
  by_cases he : b = je
  · refine ⟨{prepare t c with eip := pc + BitVec.ofNat 32 len + off}, tick_dispatch hf ?_,
      yes he _ ⟨rfl,v.mem,v.dx,v.ax,v.keep,v.fp,v.known c⟩⟩
    simp only [dispatch,cond,beq_iff_eq.mpr he,if_true]
    have ep : (prepare t c).eip = pc := v.ip
    rw [ep]
  · refine ⟨{prepare t c with eip := pc + BitVec.ofNat 32 len}, tick_dispatch hf ?_,
      no he _ ⟨rfl,v.mem,v.dx,v.ax,v.keep,v.fp,v.known c⟩⟩
    simp only [dispatch,cond,beq_eq_false_iff_ne.mpr he,Bool.false_eq_true,if_false]
    have ep : (prepare t c).eip = pc := v.ip
    rw [ep]

theorem jump (h : Input sites entry target s) (i : Site)
    (mem : i ∈ sites) (ip : pc = i.pc) (len : Nat) (off : Word32)
    (kind : i.packet = ⟨.jump off,len⟩)
    (k : Goal s target (pc + BitVec.ofNat 32 len + off) n d a z) :
    Goal s target pc n d a z := by
  intro t v
  apply one
  intro c
  have hf := v.atSite h mem ip c
  rw [kind] at hf
  refine ⟨_,tick_dispatch hf rfl,k _ ⟨?_,v.mem,v.dx,v.ax,v.keep,v.fp,v.known c⟩⟩
  exact congrArg (fun x => x + BitVec.ofNat 32 len + off) v.ip

theorem finish (h : Input sites entry target s) (i : Site)
    (mem : i ∈ sites) (ip : pc = i.pc) (kind : i.packet = ⟨.ret 0,1⟩)
    (empty : n = 0) (zero : d = 0) : Goal s target pc n d a z := by
  intro t v
  have stack := (v.mem.frame.read h.disjoint).trans h.stack
  have same : sp t = sp s := v.keep .esp (by decide) (by decide)
  rw [← same] at stack
  apply sound (p := .line i .done)
  refine VC.ret kind ⟨v.ip.trans ip,v.mem.frame.code (h.code.loaded i mem) (h.code.apart i mem)⟩ stack ?_
  intro c
  refine ⟨rfl,v.dx.trans zero,?_,?_,v.fp,?_,v.mem.frame⟩
  · change sp t + 4 + (0 : Word16).zeroExtend 32 = _
    rw [same]; simp
  · intro r ra rd rs
    exact (read_write_other _ _ _ _ rs).trans (v.keep r ra rd)
  · intro j hj
    obtain ⟨w,hw,e⟩ := v.mem.cells j hj
    rw [e (by simp [empty])] at hw
    exact hw

theorem forget (align : d = n) (k : Goal s target pc n n a none) : Goal s target pc n d a z :=
  fun t v => k t ⟨v.ip,v.mem,v.dx.trans align,v.ax,v.keep,v.fp,by simp⟩

end Ax86.VC.Descending
