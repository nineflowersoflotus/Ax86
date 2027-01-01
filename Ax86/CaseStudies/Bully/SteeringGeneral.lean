import Ax86.CaseStudies.Bully.SteeringDecoding
import Ax86.Refinement.FloatingPoint.Rounding
import Ax86.Verification.X87.Transfer

namespace Ax86.CaseStudies.Bully.Steering
open X87

/-- Pure numerical inputs to the common continuation after either coefficient path.
    Nothing in the structure asserts a machine-execution result. -/
structure CommonNumerics (cw : Word16) where
  signExt : Extended
  adjustmentBits : Word32
  lateralBits : Word32
  adjustmentExt : Extended
  lateralExt : Extended
  signD : Dyadic
  adjustmentD : Dyadic
  lateralD : Dyadic
  p : Nat
  productExt : Extended
  productD : Dyadic
  sumExt : Extended
  sumD : Dyadic
  output : Word32
  adjLoad : widen adjustmentBits = .ok adjustmentExt
  latLoad : widen lateralBits = .ok lateralExt
  signFinite : finite signExt = .ok signD
  adjFinite : finite adjustmentExt = .ok adjustmentD
  latFinite : finite lateralExt = .ok lateralD
  pc : precision cw = some p
  productPack : asExtended (signD.mul adjustmentD)
      (quantize (signD.mul adjustmentD) p (rounding cw)) p = .ok productExt
  productFinite : finite productExt = .ok productD
  sumPack : asExtended (productD.add lateralD (rounding cw))
      (quantize (productD.add lateralD (rounding cw)) p (rounding cw)) p = .ok sumExt
  sumFinite : finite sumExt = .ok sumD
  outputPack : asSingle sumD (quantize sumD 24 (rounding cw)) = .ok output

def CommonNumerics.qMul {cw} (n : CommonNumerics cw) :=
  quantize (n.signD.mul n.adjustmentD) n.p (rounding cw)

def CommonNumerics.qAdd {cw} (n : CommonNumerics cw) :=
  quantize (n.productD.add n.lateralD (rounding cw)) n.p (rounding cw)

def CommonNumerics.qStore {cw} (n : CommonNumerics cw) :=
  quantize n.sumD 24 (rounding cw)

def stackAddr (d : Word32) : EffectiveAddress := { base := some .esp, displacement := d }

theorem stackAddr_eval (d : Word32) (s : State) :
    (stackAddr d).eval s = s.regs.read .esp + d := by
  simp [stackAddr, EffectiveAddress.eval]

/-- The input footprint is the authenticated 15-byte tail, two mapped words,
    a live x87 operand and valid control/status. ESP and TOP are not fixed. -/
structure CommonPrecondition (s : State) (n : CommonNumerics s.fpu.control) : Prop where
  ip : s.eip = joinPC
  code : BytesAt s.memory joinPC common
  ready : Ready s.fpu
  operand : s.fpu.st 0 = some n.signExt
  adj : s.memory.read32 (s.regs.read .esp + 0x24) = some n.adjustmentBits
  lateral : s.memory.read32 (s.regs.read .esp + 0x7c) = some n.lateralBits
  separated : ∀ i, i < common.length →
    Memory.Away32 (s.regs.read .esp+0x7c) (joinPC + BitVec.ofNat 32 i)

def CommonPostcondition (s t : State) (w : Word32) : Prop :=
  t.eip = exitPC ∧ t.regs.read .esp = s.regs.read .esp+16 ∧
  (∀ r, r ≠ .esp → t.regs.read r = s.regs.read r) ∧
  t.fpu.control = s.fpu.control ∧ t.fpu.status.top = s.fpu.status.top+1 ∧
  (∀ i : Index, i ≠ 7 → t.fpu.st i = s.fpu.st (1+i)) ∧
  t.fpu.st 7 = none ∧ t.memory.read32 (s.regs.read .esp+0x7c) = some w ∧
  (∀ a, Memory.Away32 (s.regs.read .esp+0x7c) a → t.memory a = s.memory a) ∧
  BytesAt t.memory joinPC common

private def mulPacket : Packet := ⟨.fp (.mem .mul (stackAddr 0x24)),4⟩
private def espPacket : Packet := ⟨.linear (.register ⟨.alu .add .esp (.imm 16),3⟩),3⟩
private def addPacket : Packet := ⟨.fp (.mem .add (stackAddr 0x6c)),4⟩
private def storePacket : Packet := ⟨.fp (.store (stackAddr 0x6c) true),4⟩

private theorem mulCert : FetchCertificate [] [0xd8,0x4c,0x24,0x24] mulPacket :=
  .more rfl (.more rfl (.more rfl (.last rfl)))
private theorem espCert : FetchCertificate [] [0x83,0xc4,0x10] espPacket :=
  .more rfl (.more rfl (.last rfl))
private theorem addCert : FetchCertificate [] [0xd8,0x44,0x24,0x6c] addPacket :=
  .more rfl (.more rfl (.more rfl (.last rfl)))
private theorem storeCert : FetchCertificate [] [0xd9,0x5c,0x24,0x6c] storePacket :=
  .more rfl (.more rfl (.more rfl (.last rfl)))

theorem common_decode_exact :
    decodeSequence 4 common = .ok ([mulPacket,espPacket,addPacket,storePacket],[]) := rfl

private theorem code_split (m : Memory) (h : BytesAt m joinPC common) :
    BytesAt m 0x6139af [0xd8,0x4c,0x24,0x24] ∧
    BytesAt m 0x6139b3 [0x83,0xc4,0x10] ∧
    BytesAt m 0x6139b6 [0xd8,0x44,0x24,0x6c] ∧
    BytesAt m 0x6139ba [0xd9,0x5c,0x24,0x6c] := by
  simp only [common, joinPC, BytesAt] at h
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,_⟩ := h
  exact ⟨⟨a,b,c,d,trivial⟩,⟨e,f,g,trivial⟩,⟨h,i,j,k,trivial⟩,⟨l,m,n,o,trivial⟩⟩

set_option maxHeartbeats 3000000

/-- Symbolic execution of the four authentic common-tail instructions.
    The numerical packing guards constrain only finite arithmetic range; no
    execution or mathematical postcondition is assumed. -/
theorem steering_execution_general (s : State) (n : CommonNumerics s.fpu.control)
    (h : CommonPrecondition s n) :
    ∃ t, runFuel 4 s = .ok t ∧ CommonPostcondition s t n.output := by
  let f1 := roundedTop s.fpu n.productExt n.qMul
  let s1 : State := {s with fpu := f1, eip := 0x6139b3}
  let s2 : State := execute ⟨.alu .add .esp (.imm 16),3⟩ s1
  let f3 := roundedTop f1 n.sumExt n.qAdd
  let s3 : State := {s2 with fpu := f3, eip := 0x6139ba}
  have hready1 : Ready f1 := roundedTop_ready _ _ _ h.ready
  have hpc1 : precision f1.control = some n.p := n.pc
  have hc1 : calculate s.fpu .mul 0 n.adjustmentExt false = .ok f1 :=
    calculate_top _ _ _ _ _ _ _ _ h.operand n.signFinite n.adjFinite n.pc h.ready n.productPack
  have hread1 : readSingle s (stackAddr 0x24) = .ok n.adjustmentExt :=
    readSingle_of _ _ _ _ (by rw [stackAddr_eval]; exact h.adj) n.adjLoad
  have he1 := mem_transfer s (stackAddr 0x24) .mul _ _ h.ready hread1 hc1
  obtain ⟨b1,b2,b3,b4⟩ := code_split _ h.code
  have ht1 : tick s = .ok s1 := by
    apply tick_dispatch (p := mulPacket)
    · rw [h.ip]
      exact mulCert.fetch_ok b1 (by decide)
    · simp only [mulPacket,dispatch,he1,h.ip]
      rfl
  have hs2ip : s2.eip = 0x6139b6 := rfl
  have ht2 : tick s1 = .ok s2 := by
    apply tick_dispatch (p := espPacket)
    · exact espCert.fetch_ok b2 (by decide)
    · rfl
  have hs2addr : (stackAddr 0x6c).eval s2 = s.regs.read .esp+0x7c := by
    rw [stackAddr_eval]
    change (s.regs.write .esp (s.regs.read .esp+16)).read .esp + 0x6c = _
    rw [read_write_same, BitVec.add_assoc]
    rfl
  have hread3 : readSingle s2 (stackAddr 0x6c) = .ok n.lateralExt :=
    readSingle_of _ _ _ _ (by rw [hs2addr]; exact h.lateral) n.latLoad
  have hc3 : calculate s2.fpu .add 0 n.lateralExt false = .ok f3 :=
    calculate_top _ _ _ _ _ _ _ _ (roundedTop_st _ _ _) n.productFinite n.latFinite
      hpc1 hready1 n.sumPack
  have he3 := mem_transfer s2 (stackAddr 0x6c) .add _ _ hready1 hread3 hc3
  have ht3 : tick s2 = .ok s3 := by
    apply tick_dispatch (p := addPacket)
    · rw [hs2ip]
      exact addCert.fetch_ok b3 (by decide)
    · simp only [addPacket,dispatch,he3,hs2ip]
      rfl
  obtain ⟨m,hm⟩ := Memory.write32_exists h.lateral n.output
  have hready3 : Ready f3 := roundedTop_ready _ _ _ hready1
  have hs3addr : (stackAddr 0x6c).eval s3 = s.regs.read .esp+0x7c := hs2addr
  have hmem3 : s3.memory.write32 ((stackAddr 0x6c).eval s3) n.output = some m := by
    rw [hs3addr]; exact hm
  have he4 := store_transfer s3 (stackAddr 0x6c) n.sumExt n.sumD n.output m true
    hready3 (roundedTop_st _ _ _) n.sumFinite n.outputPack hmem3
  let t : State := {s3 with memory := m, fpu := dropTop (roundedStatus f3 n.qStore), eip := exitPC}
  have ht4 : tick s3 = .ok t := by
    apply tick_dispatch (p := storePacket)
    · exact storeCert.fetch_ok b4 (by decide)
    · simp only [storePacket,dispatch,he4]
      rfl
  refine ⟨t, ?_, ?_⟩
  · simp only [runFuel,ht1,ht2,ht3,ht4]
  · refine ⟨rfl, ?_, ?_, rfl, rfl, ?_, ?_, Memory.read32_write32 hm, ?_, ?_⟩
    · exact read_write_same _ _ _
    · intro r hr
      exact read_write_other _ _ _ _ hr
    · intro i hi
      change (dropTop (roundedStatus f3 n.qStore)).st i = _
      rw [pop_index _ _ hi, rounded_st, roundedTop_frame, roundedTop_frame]
      all_goals intro he; apply hi; bv_decide
    · change (dropTop (roundedStatus f3 n.qStore)).st 7 = none
      unfold dropTop Stack.st
      have e : (roundedStatus f3 n.qStore).status.top + 1 + 7 =
          (roundedStatus f3 n.qStore).status.top := by bv_decide
      simp only [e, if_true]
    · intro a ha
      exact Memory.write32_frame hm ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
    · exact Memory.hasBytes_frame hm h.code h.separated

/-- Connect actual instruction fetching and the final binary32 memory store
    to a half-quantum error bound relative to the already-rounded x87 sum.
    The intermediate multiplication/addition errors are not included here. -/
theorem steering_store_refinement (s : State) (n : CommonNumerics s.fpu.control)
    (h : CommonPrecondition s n)
    (rc : rounding s.fpu.control = .nearestEven)
    (hn : n.sumD.mant ≠ 0) (hw : 24 ≤ leading n.sumD.mant n.sumD.mant+1)
    (hs : 2^23 ≤ n.qStore.significand) (ht : n.qStore.significand < 2^24)
    (he : -126 ≤ n.qStore.unbiased) (hh : n.qStore.unbiased ≤ 127) :
    ∃ (t : State) (v : Int), runFuel 4 s = .ok t ∧ CommonPostcondition s t n.output ∧
      gridValue (binary32 n.output) n.sumD.exp v ∧
      2 * (v - signedMant n.sumD.neg n.sumD.mant).natAbs ≤ quantum n.sumD 24 := by
  obtain ⟨t,hr,hp⟩ := steering_execution_general s n h
  unfold CommonNumerics.qStore at hs ht he hh
  rw [rc] at hs ht he hh
  have pack := n.outputPack
  rw [rc] at pack
  obtain ⟨v,hv,err⟩ := single_nearest_refinement _ _ hn hw hs ht he hh pack
  exact ⟨t,v,hr,hp,hv,err⟩

#print axioms steering_store_refinement
#print axioms steering_execution_general
end Ax86.CaseStudies.Bully.Steering

namespace Ax86.CaseStudies.Bully.Steering
/-- Package the symbolic tail as a generic relational block contract. The
    witness retains the pure numerical range guards for composition. -/
theorem common_block_contract :
    BlockContract 4 (fun s => ∃ n : CommonNumerics s.fpu.control, CommonPrecondition s n)
      (fun s t => ∃ n : CommonNumerics s.fpu.control,
        CommonPrecondition s n ∧ CommonPostcondition s t n.output) := by
  rintro s ⟨n,h⟩
  obtain ⟨t,hr,hp⟩ := steering_execution_general s n h
  exact ⟨t,hr,n,h,hp⟩
end Ax86.CaseStudies.Bully.Steering
