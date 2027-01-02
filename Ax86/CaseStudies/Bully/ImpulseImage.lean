import Ax86.Binary.Image
import Ax86.CaseStudies.Bully.ImpulseChain
import Ax86.Verification.Block

namespace Ax86.CaseStudies.Bully.Velocity
open VC X87

def horizontal := impulse.take 87

/-- Preconditions on the initial state. The scalar witnesses certify arithmetic
    and packing only. No intermediate machines or post-store fetches are inputs. -/
structure HorizontalInput (s : State) (mass : Word32) (p : Nat)
    (a c d l j k z x y : Word32) : Prop where
  ip : s.eip = 0x46a7e9
  cfg : Config s.fpu p
  free : s.fpu.st 7 = none
  free2 : s.fpu.st 6 = none
  normal : Normal32 mass
  read : s.memory.read32 (massField.eval s) = some mass
  pos : (decoded32 mass).neg = false
  nz : (decoded32 mass).mant ≠ 0
  ext : ExtendedRange numerator (divideQ numerator (decoded32 mass) p .nearestEven) p
  lo : -16382 < (divideQ numerator (decoded32 mass) p .nearestEven).unbiased
  range : let v := inverseD (decoded32 mass) p
          SingleRange v (quantize v 24 .nearestEven)
  pack : let v := inverseD (decoded32 mass) p
         asSingle v (quantize v 24 .nearestEven) = .ok l
  xprod : Product l a j p
  yprod : Product l c k p
  zprod : Product l d z p
  raw1 : s.memory.read32 (rawX.eval s) = some a
  raw2 : s.memory.read32 (rawY.eval s) = some c
  raw3 : s.memory.read32 (rawZ.eval s) = some d
  rx : s.memory.read32 (vx.eval s) = some x
  ry : s.memory.read32 (vy.eval s) = some y
  nx : Normal32 x
  ny : Normal32 y
  nj : Normal32 j
  nk : Normal32 k
  ax : Range (opD .add j x) p
  ay : Range (opD .add y k) p
  mapped : ∀ f ∈ [scale,dx,dy,dz], ∃ old, s.memory.read32 (f.eval s) = some old
  apart : ∀ f ∈ [scale,dx,dy,dz], ∀ g ∈ [vx,vy], Separate (f.eval s) (g.eval s)
  protectedCode : Outside (writes s) 0x46a7e9 87

local macro "separate_scratch" : tactic =>
  `(tactic| (simp only [Separate, Memory.Away32, dx, dy, dz, scale, field, EffectiveAddress.eval]
    <;> bv_decide (config := { enums := false })))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem horizontal_inputs {s mass p a c d l j k z x y}
    (h : HorizontalInput s mass p a c d l j k z x y)
    (code : BytesAt s.memory 0x46a7e9 horizontal) :
    Entry s mass p ∧ ∃ m0 m1 m2 m3,
      Inputs s (decoded32 mass) p a c d l j k z m0 m1 m2 m3 ∧ Finish s m3 x y j k p := by
  obtain ⟨_,r0⟩ := h.mapped scale (by simp)
  obtain ⟨_,r1⟩ := h.mapped dx (by simp)
  obtain ⟨_,r2⟩ := h.mapped dy (by simp)
  obtain ⟨_,r3⟩ := h.mapped dz (by simp)
  obtain ⟨m0,w0⟩ := Memory.write32_exists r0 l
  obtain ⟨m1,w1⟩ := Memory.write32_exists
    ((Memory.field_frame w0 (b := dx.eval s) (by separate_scratch)).trans r1) j
  obtain ⟨m2,w2⟩ := Memory.write32_exists
    ((Memory.field_frame w1 (b := dy.eval s) (by separate_scratch)).trans
      ((Memory.field_frame w0 (by separate_scratch)).trans r2)) k
  obtain ⟨m3,w3⟩ := Memory.write32_exists
    ((Memory.field_frame w2 (b := dz.eval s) (by separate_scratch)).trans
      ((Memory.field_frame w1 (by separate_scratch)).trans
        ((Memory.field_frame w0 (by separate_scratch)).trans r3))) z
  have keep (g : EffectiveAddress) (hg : g ∈ [vx,vy]) :
      m3.read32 (g.eval s) = s.memory.read32 (g.eval s) := by
    rw [Memory.field_frame w3 (h.apart dz (by simp) g hg),
        Memory.field_frame w2 (h.apart dy (by simp) g hg),
        Memory.field_frame w1 (h.apart dx (by simp) g hg),
        Memory.field_frame w0 (h.apart scale (by simp) g hg)]
  have c0 := (Frame.store w0).code code (fun i hi h0 => h.protectedCode i hi (.inl h0))
  have c1 := (Frame.store w1).code c0 (fun i hi h1 => h.protectedCode i hi (.inr (.inl h1)))
  have c2 := (Frame.store w2).code c1 (fun i hi h2 => h.protectedCode i hi (.inr (.inr (.inl h2))))
  have c3 := (Frame.store w3).code c2 (fun i hi h3 =>
    h.protectedCode i hi (.inr (.inr (.inr (.inl h3)))))
  have afterX (i n : Nat) (hn : i+n ≤ 87) :
      CodeAt m3 (0x46a7e9 + BitVec.ofNat 32 i) ((horizontal.drop i).take n) (vx.eval s) := by
    refine ⟨c3.slice i n, ?_⟩
    intro u hu
    have hu' : u < n := Nat.lt_of_lt_of_le hu (List.length_take_le _ _)
    apply Classical.byContradiction
    intro bad
    apply h.protectedCode (i+u) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc]
    exact .inr (.inr (.inr (.inr (.inl bad))))
  refine ⟨⟨h.ip,h.cfg,h.free,h.free2,h.normal,h.read,code.slice 0 6,code.slice 6 2⟩,
    m0,m1,m2,m3,⟨h.pos,h.nz,h.ext,h.lo,h.range,h.pack,h.xprod,h.yprod,h.zprod,
      w0,w1,w2,w3,h.raw1,h.raw2,h.raw3,code.slice 8 2,code.slice 10 4,c0.slice 14 4,
      c0.slice 18 2,c0.slice 20 7,c0.slice 27 4,c1.slice 31 2,c1.slice 33 7,
      c1.slice 40 4,c2.slice 44 7,c2.slice 51 4⟩,
    ⟨c3.slice 55 4,c3.slice 59 6,c3.slice 65 6,afterX 71 6 (by decide),
      afterX 77 4 (by decide),afterX 81 6 (by decide),
      (keep vx (by simp)).trans h.rx,(keep vy (by simp)).trans h.ry,
      ?_,h.nx,h.ny,h.nj,h.nk,h.ax,h.ay⟩⟩
  have dis := h.apart dy (by simp) vx (by simp)
  unfold Separate Memory.Away32 at dis ⊢
  bv_decide (config := { enums := false })

#print axioms horizontal_inputs
end Ax86.CaseStudies.Bully.Velocity
