import Ax86.Verification.Structured
import Ax86.Examples.Conditional

namespace Ax86.Examples.Fill
open VC

def bytes : List Word8 := [0x85,0xd2,0x74,6,0x4a,0x89,0x14,0x91,0xeb,0xf6,0xc3]
def je : Site := ⟨0x1002,[0x74,6],⟨.branch 4 6,2⟩,by ax86_decode,by decide⟩
def dec : Site := ⟨0x1004,[0x4a],⟨.linear (.register ⟨.unary .dec .edx,1⟩),1⟩,
  by ax86_decode,by decide⟩
def sib : EffectiveAddress := {base := some .ecx,index := some .edx,scale := 2}
def mov : Site := ⟨0x1005,[0x89,0x14,0x91],⟨.linear (.memory (.store sib .edx) 3),3⟩,
  by ax86_decode,by decide⟩
def back : Site := ⟨0x1008,[0xeb,0xf6],⟨.jump 0xfffffff6,2⟩,by ax86_decode,by decide⟩
def exitSite : Site := ⟨0x100a,[0xc3],⟨.ret 0,1⟩,by ax86_decode,by decide⟩

def body : Plan := .line Conditional.test (.node je (fun z =>
  if z then .line exitSite .done else .line dec (.line mov (.line back .done))))

def count (s : State) := s.regs.read .edx
def rank (s : State) := (count s).toNat
def base (s : State) := s.regs.read .ecx
def cell (s : State) (i : Word32) := base s + i * 4
def sp (s : State) := s.regs.read .esp
def array (s : State) : Region := fun p => ∃ i, i.toNat < rank s ∧ word (cell s i) p

structure Pre (s : State) (target : Word32) : Prop where
  ip : s.eip = 0x1000
  image : BytesAt s.memory 0x1000 bytes
  stack : s.memory.read32 (sp s) = some target
  size : rank s < 2^30
  mapped : ∀ i : Word32, i.toNat < rank s → ∃ v, s.memory.read32 (cell s i) = some v
  sep : Outside (array s) 0x1000 11
  disjoint : ∀ p, word (sp s) p → ¬ array s p

structure Post (s : State) (target : Word32) (t : State) : Prop where
  returned : t.eip = target
  empty : count t = 0
  restored : sp t = sp s + 4
  preserved : ∀ r, r ≠ .edx → r ≠ .esp → t.regs.read r = s.regs.read r
  fp : t.fpu = s.fpu
  result : ∀ i : Word32, i.toNat < rank s → t.memory.read32 (cell s i) = some i
  frame : Frame (array s) s.memory t.memory

structure Inv (s t : State) : Prop where
  ip : t.eip = 0x1000
  preserved : ∀ r, r ≠ .edx → t.regs.read r = s.regs.read r
  fp : t.fpu = s.fpu
  bound : rank t ≤ rank s
  cells : ∀ i : Word32, i.toNat < rank s →
    ∃ v, t.memory.read32 (cell s i) = some v ∧ (rank t ≤ i.toNat → v = i)
  frame : Frame (array s) s.memory t.memory

theorem distinct (s : State) (i j : Word32) (hi : i < 0x40000000)
    (hj : j < 0x40000000) (ne : i ≠ j) : ∀ p, word (cell s j) p → ¬ word (cell s i) p := by
  intro p
  unfold word Memory.Away32 cell
  change i.toNat < 1073741824 at hi
  change j.toNat < 1073741824 at hj
  have dis (a b : Word32) (ha : a.toNat < 4) (hb : b.toNat < 4) :
      base s + j * 4 + a ≠ base s + i * 4 + b := by
    intro e
    rw [BitVec.add_assoc,BitVec.add_assoc] at e
    have cancel (u v w : Word32) (h : u+v = u+w) : v = w := by bv_decide
    have q := congrArg BitVec.toNat (cancel _ _ _ e)
    simp only [BitVec.toNat_add,BitVec.toNat_mul,show (4:Word32).toNat = 4 by rfl] at q
    have nij : i.toNat ≠ j.toNat := fun h => ne (BitVec.eq_of_toNat_eq h)
    omega
  intro hjp hip
  have cover (x : Word32) (h : ¬ (p ≠ x ∧ p ≠ x+1 ∧ p ≠ x+2 ∧ p ≠ x+3)) :
      ∃ a : Word32, a.toNat < 4 ∧ p = x+a := by
    by_cases z : p = x
    · exact ⟨0,by decide,by simpa using z⟩
    by_cases o : p = x+1
    · exact ⟨1,by decide,o⟩
    by_cases t : p = x+2
    · exact ⟨2,by decide,t⟩
    exact ⟨3,by decide,Classical.byContradiction (fun k => h ⟨z,o,t,k⟩)⟩
  obtain ⟨a,ha,ea⟩ := cover _ hjp
  obtain ⟨b,hb,eb⟩ := cover _ hip
  exact dis a b ha hb (ea.symm.trans eb)

theorem initial {s target} (h : Pre s target) : Inv s s := by
  refine ⟨h.ip,fun _ _ => rfl,rfl,Nat.le_refl _,?_,fun _ _ => rfl⟩
  intro i hi
  obtain ⟨v,hv⟩ := h.mapped i hi
  exact ⟨v,hv,by omega⟩

theorem decrease (x : Word32) (hx : x ≠ 0) :
    (x-1).toNat + 1 = x.toNat := by
  have nz : x.toNat ≠ 0 := by intro h; apply hx; exact BitVec.eq_of_toNat_eq h
  rw [BitVec.toNat_sub]
  have := x.isLt
  have h1 : (1 : Word32).toNat = 1 := rfl
  omega

theorem update {s t target} (h : Pre s target) (inv : Inv s t)
    (i : Word32) (hi : i.toNat + 1 = rank t) {m : Memory}
    (hw : t.memory.write32 (cell s i) i = some m) {u : State}
    (ip : u.eip = 0x1000) (regs : u.regs = t.regs.write .edx i)
    (fp : u.fpu = t.fpu) (mem : u.memory = m) :
    Inv s u ∧ rank u < rank t := by
  have ru : rank u = i.toNat := by simp [rank,count,regs]
  have bound := inv.bound
  have fr := Frame.store hw
  refine ⟨⟨ip,?_,fp.trans inv.fp,by omega,?_,?_⟩,by omega⟩
  · intro r hr
    rw [regs,read_write_other _ _ _ _ hr,inv.preserved r hr]
  · intro j hj
    rw [mem]
    by_cases eq : i = j
    · subst j; exact ⟨i,Memory.read32_write32 hw,fun _ => rfl⟩
    · have size := h.size
      have lo : i < 0x40000000 := by change i.toNat < 1073741824; omega
      have lj : j < 0x40000000 := by change j.toNat < 1073741824; omega
      rw [fr.read (distinct s i j lo lj eq)]
      obtain ⟨v,hv,later⟩ := inv.cells j hj
      have neq : i.toNat ≠ j.toNat := fun e => eq (BitVec.eq_of_toNat_eq e)
      exact ⟨v,hv,fun ge => later (by omega)⟩
  · intro p hp
    rw [mem,fr p (fun a => hp ⟨i,by omega,a⟩),inv.frame p hp]

theorem iteration {s target} (h : Pre s target) (t : State) (inv : Inv s t) :
    generate body (fun u => Post s target u ∨ (Inv s u ∧ rank u < rank t)) t := by
  have image := inv.frame.code h.image h.sep
  obtain ⟨a,b,c,d,e,f,g,j,k,l,r,_⟩ := image
  have same : sp t = sp s := inv.preserved .esp (by decide)
  have stack : t.memory.read32 (sp t) = some target := by
    rw [same,inv.frame.read h.disjoint,h.stack]
  unfold body
  refine testSelf (i := Conditional.test) (r := .edx) (k := 2) (n := 2)
    rfl ⟨inv.ip,a,b,trivial⟩ ?_
  rw [advanceIP,inv.ip]
  refine branch (i := je) (cc := 4) (d := 6) (n := 2) rfl ⟨rfl,c,d,trivial⟩
    (zero_flag (count t)) ?_
  intro u
  by_cases hz : count t = 0
  · rw [beq_iff_eq.mpr hz]
    refine VC.ret (i := exitSite) (k := 0) (n := 1) rfl ⟨rfl,r,trivial⟩ stack ?_
    intro v
    refine Or.inl ⟨rfl,?_,?_,?_,inv.fp,?_,inv.frame⟩
    · exact hz
    · change sp t + 4 + (0 : Word16).zeroExtend 32 = _
      rw [same]; simp
    · intro q hq ne
      change (t.regs.write .esp _).read q = _
      rw [read_write_other _ _ _ _ ne,inv.preserved q hq]
    · intro idx hi
      obtain ⟨w,hw,eq⟩ := inv.cells idx hi
      rw [eq (by simp [rank,hz])] at hw
      exact hw
  · rw [beq_eq_false_iff_ne.mpr hz]
    let i := count t - 1
    have hi : i.toNat + 1 = rank t := decrease _ hz
    have bound := inv.bound
    have low : i.toNat < rank s := by omega
    obtain ⟨old,read,_⟩ := inv.cells i low
    obtain ⟨m,hw⟩ := Memory.write32_exists read i
    have localFrame : Frame (array s) t.memory m :=
      fun p hp => Frame.store hw p (fun hp' => hp ⟨i,low,hp'⟩)
    have still := localFrame.code (inv.frame.code h.image h.sep) h.sep
    obtain ⟨_,_,_,_,_,_,_,_,bk,off,_⟩ := still
    refine node (i := dec) ⟨rfl,e,trivial⟩ ?_
    intro v
    refine ⟨_,rfl,?_⟩
    refine VC.store (i := mov) (a := sib) (r := .edx) (k := 3) (n := 3) (m := m)
      rfl ⟨rfl,f,g,j,trivial⟩ ?_ ?_
    · change t.memory.write32 ((t.regs.read .ecx + i*4)+0) i = some m
      rw [inv.preserved .ecx (by decide)]
      simpa [cell,base] using hw
    intro w
    refine node (i := back) ⟨rfl,bk,off,trivial⟩ ?_
    intro z
    refine ⟨_,rfl,Or.inr ?_⟩
    refine update h inv i hi hw ?_ rfl rfl rfl
    change (0x100a : Word32) + 0xfffffff6 = 0x1000
    decide

theorem encoding : EncodedSequence bytes
    [Conditional.test.packet,je.packet,dec.packet,mov.packet,back.packet,exitSite.packet] :=
  .integer .testEDX (.integer (.jz 6) (.integer .decEDX (.integer .sibIndex
    (.integer (.jmp 0xf6) (.integer .ret .nil)))))

theorem fill_correct {s target} (h : Pre s target) :
    Total (Post s target) s :=
  VC.loop (I := Inv s) rank body (iteration h) s (initial h)

theorem binary_correct {s target} (h : Pre s target) :
    ∃ n t, runFuel n s = .ok t ∧ Post s target t := (fill_correct h).run

#print axioms binary_correct
end Ax86.Examples.Fill
