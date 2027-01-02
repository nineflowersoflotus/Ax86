import Ax86.Verification.X87.Stable
import Ax86.Verification.X87.Field
import Ax86.CaseStudies.Bully.VelocityBytes
namespace Ax86.CaseStudies.Bully.Velocity
open X87
def field (r : Reg32) (d : Word32) : EffectiveAddress := {base := some r, displacement := d}
def vx := field .esi 0x124
def vy := field .esi 0x128
def dx := field .esp 4
def dy := field .esp 8
def bx := field .ebx 0
def byField := field .ebx 4
def scale := field .esp 16

def i0 : List Word8 := [0xd9,0x44,0x24,0x4]
theorem i0cert : FetchCertificate [] i0 ⟨.fp (.load dx),4⟩ :=
  .more rfl (.more rfl (.more rfl (.last rfl)))
def i1 : List Word8 := [0xd8,0x86,0x24,0x1,0x0,0x0]
theorem i1cert : FetchCertificate [] i1 ⟨.fp (.mem .add vx),6⟩ :=
  .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.last rfl)))))
def i2 : List Word8 := [0xd9,0x9e,0x24,0x1,0x0,0x0]
theorem i2cert : FetchCertificate [] i2 ⟨.fp (.store vx true),6⟩ :=
  .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.last rfl)))))
def i3 : List Word8 := [0xd9,0x86,0x28,0x1,0x0,0x0]
theorem i3cert : FetchCertificate [] i3 ⟨.fp (.load vy),6⟩ :=
  .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.last rfl)))))
def i4 : List Word8 := [0xd8,0x44,0x24,0x8]
theorem i4cert : FetchCertificate [] i4 ⟨.fp (.mem .add dy),4⟩ :=
  .more rfl (.more rfl (.more rfl (.last rfl)))
def i5 : List Word8 := [0xd9,0x9e,0x28,0x1,0x0,0x0]
theorem i5cert : FetchCertificate [] i5 ⟨.fp (.store vy true),6⟩ :=
  .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.last rfl)))))
theorem impulseSlice : (impulse.drop 55).take 32 = i0 ++ i1 ++ i2 ++ i3 ++ i4 ++ i5 := rfl
def d0 : List Word8 := [0xd9,0x3]
theorem d0cert : FetchCertificate [] d0 ⟨.fp (.load bx),2⟩ :=
  .more rfl (.last rfl)
def d1 : List Word8 := [0xd9,0x44,0x24,0x10]
theorem d1cert : FetchCertificate [] d1 ⟨.fp (.load scale),4⟩ :=
  .more rfl (.more rfl (.more rfl (.last rfl)))
def d2 : List Word8 := [0xd9,0xc0]
theorem d2cert : FetchCertificate [] d2 ⟨.fp (.dup 0),2⟩ :=
  .more rfl (.last rfl)
def d3 : List Word8 := [0xde,0xca]
theorem d3cert : FetchCertificate [] d3 ⟨.fp (.reg .mul 2 true),2⟩ :=
  .more rfl (.last rfl)
def d4 : List Word8 := [0xd9,0xc9]
theorem d4cert : FetchCertificate [] d4 ⟨.fp (.exchange 1),2⟩ :=
  .more rfl (.last rfl)
def d5 : List Word8 := [0xd9,0x1b]
theorem d5cert : FetchCertificate [] d5 ⟨.fp (.store bx true),2⟩ :=
  .more rfl (.last rfl)
def d6 : List Word8 := [0xd9,0xc0]
theorem d6cert : FetchCertificate [] d6 ⟨.fp (.dup 0),2⟩ :=
  .more rfl (.last rfl)
def d7 : List Word8 := [0xd8,0x4b,0x4]
theorem d7cert : FetchCertificate [] d7 ⟨.fp (.mem .mul byField),3⟩ :=
  .more rfl (.more rfl (.last rfl))
def d8 : List Word8 := [0xd9,0x5b,0x4]
theorem d8cert : FetchCertificate [] d8 ⟨.fp (.store byField true),3⟩ :=
  .more rfl (.more rfl (.last rfl))
theorem inlineScaleSlice : (inlineScale.drop 29).take 22 = d0 ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ d6 ++ d7 ++ d8 := rfl

structure CodeAt (m : Memory) (pc : Address) (bs : List Word8) (a : Address) : Prop where
  bytes : BytesAt m pc bs
  sep : ∀ i, i < bs.length → Memory.Away32 a (pc + BitVec.ofNat 32 i)

theorem CodeAt.afterWrite {m n pc bs a w} (h : CodeAt m pc bs a)
    (hw : m.write32 a w = some n) : BytesAt n pc bs :=
  Memory.hasBytes_frame hw h.bytes h.sep

structure PairPost (s t : State) (a b last : Address) (x y : Dyadic) : Prop where
  ip : t.eip = last
  regs : t.regs = s.regs
  flags : t.flags = s.flags
  cw : t.fpu.control = s.fpu.control
  output : ∃ u v, t.memory.read32 a = some u ∧ t.memory.read32 b = some v ∧
    binary32 u = .finite x ∧ binary32 v = .finite y
  frame : ∀ j, Memory.Away32 a j → Memory.Away32 b j → t.memory j = s.memory j

theorem pairWrites {s t : State} {m : Memory} {a b last u v x y}
    (ip : t.eip = last) (regs : t.regs = s.regs) (flags : t.flags = s.flags)
    (cw : t.fpu.control = s.fpu.control)
    (hu : s.memory.write32 a u = some m) (hv : m.write32 b v = some t.memory)
    (hx : binary32 u = .finite x) (hy : binary32 v = .finite y)
    (sep : Separate b a) : PairPost s t a b last x y := by
  refine ⟨ip,regs,flags,cw,⟨u,v,(Memory.field_frame hv sep).trans (Memory.read32_write32 hu),
    Memory.read32_write32 hv,hx,hy⟩,?_⟩
  intro j ha hb
  exact (Memory.write32_frame hv hb.1 hb.2.1 hb.2.2.1 hb.2.2.2).trans
    (Memory.write32_frame hu ha.1 ha.2.1 ha.2.2.1 ha.2.2.2)

structure Impulse (s : State) (x y j k : Word32) (p : Nat) : Prop where
  ip : s.eip = 0x46a820
  cfg : Config s.fpu p
  free : s.fpu.slots (s.fpu.status.top-1) = none
  c0 : BytesAt s.memory 0x46a820 i0
  c1 : BytesAt s.memory 0x46a824 i1
  c2 : BytesAt s.memory 0x46a82a i2
  c3 : CodeAt s.memory 0x46a830 i3 (vx.eval s)
  c4 : CodeAt s.memory 0x46a836 i4 (vx.eval s)
  c5 : CodeAt s.memory 0x46a83a i5 (vx.eval s)
  rx : s.memory.read32 (vx.eval s) = some x
  ry : s.memory.read32 (vy.eval s) = some y
  rj : s.memory.read32 (dx.eval s) = some j
  rk : s.memory.read32 (dy.eval s) = some k
  sep : Separate (vx.eval s) (dy.eval s)
  nx : Normal32 x
  ny : Normal32 y
  nj : Normal32 j
  nk : Normal32 k
  ax : Range (opD .add j x) p
  ay : Range (opD .add y k) p

theorem adjacent (s : State) : Separate (vx.eval s) (vy.eval s) ∧ Separate (vy.eval s) (vx.eval s) := by
  simp [Separate,Memory.Away32,vx,vy,field,EffectiveAddress.eval]
  <;> bv_decide (config := { enums := false })

theorem linear_stable {s x y j k p} (h : Impulse s x y j k p) :
    ∃ t, Stable 6 s t ∧ runFuel 6 s = .ok t ∧ PairPost s t (vx.eval s) (vy.eval s) 0x46a840
      (resultD (opD .add j x) p) (resultD (opD .add y k) p) ∧
      t.fpu.status.top = s.fpu.status.top ∧ t.fpu.slots = s.fpu.slots := by
  obtain ⟨f,m,u,run,hu,hx,cf,fc,ft,fs⟩ := triple (src := dx) (a := vx) (dst := vx)
    (i := 4) (n := 6) (k := 6) h.cfg h.free h.nj h.nx h.rj h.rx h.rx
    (by rw [h.ip]; exact i0cert.fetch_ok h.c0 (by decide))
    (by rw [h.ip]; exact i1cert.fetch_ok h.c1 (by decide))
    (by rw [h.ip]; exact i2cert.fetch_ok h.c2 (by decide)) h.ax
  have left := Stable.three (src := dx) (op := .add) (a := vx) (dst := vx) (i := 4) (n := 6) (k := 6)
    (by rw [h.ip]; exact i0cert.fetch_ok h.c0 (by decide))
    (by rw [h.ip]; exact i1cert.fetch_ok h.c1 (by decide))
    (by rw [h.ip]; exact i2cert.fetch_ok h.c2 (by decide)) run
  rw [h.ip] at left run
  let r : State := {s with fpu := f, memory := m, eip := 0x46a830}
  change runFuel 3 s = .ok r at run
  have ry := (Memory.field_frame hu (adjacent s).1).trans h.ry
  have rk := (Memory.field_frame hu h.sep).trans h.rk
  have free : f.slots (f.status.top-1) = none := by rw [fs,ft,h.free]
  obtain ⟨g,o,v,run2,hv,hy,_,gc,gt,gs⟩ := triple (s := r) (src := vy) (a := dy) (dst := vy)
    (i := 6) (n := 4) (k := 6) cf free h.ny h.nk ry rk ry
    (i3cert.fetch_ok (h.c3.afterWrite hu) (by decide))
    (i4cert.fetch_ok (h.c4.afterWrite hu) (by decide))
    (i5cert.fetch_ok (h.c5.afterWrite hu) (by decide)) h.ay
  let t : State := {s with fpu := g, memory := o, eip := 0x46a840}
  have right := Stable.three (s := r) (i3cert.fetch_ok (h.c3.afterWrite hu) (by decide))
    (i4cert.fetch_ok (h.c4.afterWrite hu) (by decide))
    (i5cert.fetch_ok (h.c5.afterWrite hu) (by decide)) run2
  refine ⟨t,left.join right,?_,pairWrites rfl rfl rfl (gc.trans fc) hu hv hx hy (adjacent s).2,gt.trans ft,gs.trans fs⟩
  rw [show 6 = 3+3 by rfl,runFuel_append,run]
  exact run2

theorem linear_impulse_execution {s x y j k p} (h : Impulse s x y j k p) :
    ∃ t, runFuel 6 s = .ok t ∧ PairPost s t (vx.eval s) (vy.eval s) 0x46a840
      (resultD (opD .add j x) p) (resultD (opD .add y k) p) ∧
      t.fpu.status.top = s.fpu.status.top ∧ t.fpu.slots = s.fpu.slots := by
  obtain ⟨t,_,r,post⟩ := linear_stable h
  exact ⟨t,r,post⟩

#print axioms linear_impulse_execution
end Ax86.CaseStudies.Bully.Velocity
