import Ax86.Verification.Footprint

namespace Ax86.VC

theorem condition_known {s : State} {cc b} (h : condition s.flags cc = some b)
    (c : Option Choices) : condition (prepare s c).flags cc = some b := by
  cases c with
  | none => exact h
  | some v => exact condition_refines _ v _ _ h

theorem branch {i : Site} {k Q s cc d n b}
    (kind : i.packet = ⟨.branch cc d,n⟩) (atPC : i.present s)
    (known : condition s.flags cc = some b)
    (tail : ∀ c, generate (k b) Q {prepare s c with
      eip := if b then advanceIP s n + d else advanceIP s n}) :
    generate (.node i k) Q s := by
  apply node atPC
  intro c
  rw [kind]
  simp only [taken,dispatch,condition_known known c]
  cases b <;> exact ⟨_,rfl,tail c⟩

theorem ret {i : Site} {Q s k n pc}
    (kind : i.packet = ⟨.ret k,n⟩) (atPC : i.present s)
    (stack : s.memory.read32 (s.regs.read .esp) = some pc)
    (post : ∀ c, Q {(prepare s c).setReg .esp (s.regs.read .esp + 4 + k.zeroExtend 32)
      with eip := pc}) : generate (.line i .done) Q s := by
  apply node atPC
  intro c
  have hr : (prepare s c).memory.read32 ((prepare s c).regs.read .esp) = some pc := stack
  simp only [kind,dispatch,hr]
  exact ⟨_,rfl,post c⟩

theorem store {i : Site} {Q s rest a r n k m}
    (kind : i.packet = ⟨.linear (.memory (.store a r) k),n⟩) (atPC : i.present s)
    (writeOK : s.memory.write32 (a.eval s) (s.regs.read r) = some m)
    (tail : ∀ c, generate rest Q {prepare s c with memory := m,eip := advanceIP s n}) :
    generate (.line i rest) Q s := by
  apply node atPC
  intro c
  have addr : a.eval (prepare s c) = a.eval s := rfl
  simp only [kind,dispatch,step,executeMemory,addr]
  have hw : (prepare s c).memory.write32 (a.eval s) ((prepare s c).regs.read r) = some m := writeOK
  rw [hw]
  exact ⟨_,rfl,tail c⟩

theorem testSelf {i : Site} {Q s rest r n k}
    (kind : i.packet = ⟨.linear (.register ⟨.alu .test r (.reg r),k⟩),n⟩)
    (atPC : i.present s)
    (tail : generate rest Q {s with flags := logicalFlags (s.regs.read r), eip := advanceIP s n}) : generate (.line i rest) Q s := by
  apply node atPC
  intro c
  rw [kind]
  simp only [dispatch,execute,evalALU,BitVec.and_self]
  exact ⟨_,rfl,tail⟩

theorem zero_flag (x : Word32) :
    condition (logicalFlags x) 4 = some (x == 0) := by
  change (some (x == 0) : Option Bool).bind (fun b => some (b != false)) = _
  cases x == 0 <;> rfl

/-- Every concrete schedule can be replayed up to the verified boundary. -/
def replay (pick : Nat → Option Choices) : Nat → State → Except Fault State
  | 0, s => .ok s
  | n+1, s => do
    let t ← tick (prepare s (pick 0))
    replay (fun i => pick (i+1)) n t

theorem Total.schedule {Q s} (h : Total Q s) (pick : Nat → Option Choices) :
    ∃ n t, replay pick n s = .ok t ∧ Q t := by
  induction h generalizing pick with
  | stop h => exact ⟨0,_,rfl,h⟩
  | step next ok _ ih =>
    obtain ⟨n,t,run,post⟩ := ih (pick 0) (fun i => pick (i+1))
    exact ⟨n+1,t,by rw [replay,ok]; exact run,post⟩

#print axioms Total.schedule
end Ax86.VC

namespace Ax86.VC

theorem storeImm {i : Site} {Q s rest a v n k m}
    (kind : i.packet = ⟨.linear (.memory (.storeImm a v) k),n⟩) (atPC : i.present s)
    (writeOK : s.memory.write32 (a.eval s) v = some m)
    (tail : ∀ c, generate rest Q {prepare s c with memory := m,eip := advanceIP s n}) :
    generate (.line i rest) Q s := by
  apply node atPC
  intro c
  have hw : (prepare s c).memory.write32 (a.eval (prepare s c)) v = some m := writeOK
  simp only [kind,dispatch,step,executeMemory,hw]
  exact ⟨_,rfl,tail c⟩

theorem testByte {i : Site} {Q s rest r v n k}
    (kind : i.packet = ⟨.linear (.register ⟨.testByteImm r v,k⟩),n⟩)
    (atPC : i.present s)
    (tail : generate rest Q {s with flags := byteLogicFlags (s.regs.read8 r &&& v), eip := advanceIP s n}) :
    generate (.line i rest) Q s := by
  apply node atPC
  intro c
  rw [kind]
  exact ⟨_,rfl,tail⟩

end Ax86.VC

namespace Ax86.VC

/-- A direct call allocates one stack word. The caller must prove the
    callee contract on the resulting memory, including code preservation. -/
theorem call {i : Site} {s Q d n m rest}
    (kind : i.packet = ⟨.call d,n⟩) (atPC : i.present s)
    (writeOK : s.memory.write32 (s.regs.read .esp - 4) (advanceIP s n) = some m)
    (callee : ∀ c, generate rest Q
      {(prepare s c).setReg .esp (s.regs.read .esp - 4) with memory := m, eip := advanceIP s n + d}) :
    generate (.line i rest) Q s := by
  apply node atPC
  intro c
  have hw : (prepare s c).memory.write32 ((prepare s c).regs.read .esp - 4)
      ((prepare s c).eip + BitVec.ofNat 32 n) = some m := writeOK
  simp only [kind,dispatch,hw]
  exact ⟨_,rfl,callee c⟩
end Ax86.VC
