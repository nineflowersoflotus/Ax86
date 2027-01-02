import Ax86.Verification.Flow
namespace Ax86.Image
open VC

structure Segment where
  va : Nat
  offset : Nat
  size : Nat
  span : Nat
  exec : Bool
  deriving Repr

structure Layout where
  entry : Nat
  segments : List Segment

def byte (b : ByteArray) (i : Nat) : Option Nat := (b.data[i]?).map UInt8.toNat
def u16 (b : ByteArray) (i : Nat) : Option Nat := do
  return (← byte b i) + 256 * (← byte b (i+1))
def u32 (b : ByteArray) (i : Nat) : Option Nat := do
  return (← u16 b i) + 65536 * (← u16 b (i+2))

def add (b : ByteArray) (xs : List Segment) (seg : Segment) : Option (List Segment) := do
  guard (seg.va + seg.span ≤ 2^32 && seg.size ≤ seg.span && seg.offset + seg.size ≤ b.size)
  if seg.span == 0 then return xs
  guard (xs.all fun t => seg.va + seg.span ≤ t.va || t.va + t.span ≤ seg.va)
  return seg :: xs

-- Header reads are total only inside explicitly checked extents.
private def w (b : ByteArray) (i : Nat) := (u32 b i).getD 0
private def h (b : ByteArray) (i : Nat) := (u16 b i).getD 0

private def sectionPE (b : ByteArray) (base p : Nat) : Segment :=
  let v := w b (p+8)
  let raw := w b (p+16)
  let span := if v == 0 then raw else v
  ⟨base + w b (p+12),w b (p+20),min raw span,span,(w b (p+36)).testBit 29⟩

private def table (b : ByteArray) (entry start stride count : Nat)
    (read : Nat → Option Segment) : Option Layout := do
  guard (entry < 2^32 && count ≤ 1024 && start + stride*count ≤ b.size)
  let mut segs := []
  for i in [:count] do
    if let some seg := read (start+stride*i) then
      segs ← add b segs seg
  guard (!segs.isEmpty)
  return ⟨entry,segs⟩

/-- Preferred-base i386 PE32 mapping. Exclude file alignment padding. -/
def pe (b : ByteArray) : Option Layout :=
  let p := w b 60
  let sz := h b (p+20)
  let base := w b (p+52)
  if b.size ≥ 64 && h b 0 == 0x5a4d && w b p == 0x4550 && h b (p+4) == 0x14c &&
      sz ≥ 64 && h b (p+24) == 0x10b then
    table b (base + w b (p+40)) (p+24+sz) 40 (h b (p+6)) (fun i => some (sectionPE b base i))
  else none

private def segmentELF (b : ByteArray) (p : Nat) : Option Segment :=
  if w b p == 1 then
    some ⟨w b (p+8),w b (p+4),w b (p+16),w b (p+20),(w b (p+24)).testBit 0⟩
  else none

def elf (b : ByteArray) : Option Layout :=
  if b.size ≥ 52 && w b 0 == 0x464c457f && h b 4 == 257 && byte b 6 == some 1 &&
      h b 16 == 2 && h b 18 == 3 && w b 20 == 1 && h b 42 ≥ 32 then
    table b (w b 24) (w b 28) (h b 42) (h b 44) (segmentELF b)
  else none

def parse (b : ByteArray) (fmt : String) (base : Nat) : Option Layout := do
  match fmt with
  | "pe" => pe b
  | "elf" => elf b
  | "raw" =>
    guard (b.size > 0 && base+b.size ≤ 2^32)
    return ⟨base,[⟨base,0,b.size,b.size,true⟩]⟩
  | _ => none

def offset (g : Segment) (a : Address) : Option Nat :=
  if g.exec && g.va ≤ a.toNat && a.toNat < g.va + g.size then
    some (g.offset + (a.toNat - g.va)) else none

theorem offset_valid {a g j} (h : offset g a = some j) :
    g.exec = true ∧ g.va ≤ a.toNat ∧ g.offset ≤ j ∧ j < g.offset+g.size ∧
    j - g.offset = a.toNat - g.va := by
  simp only [offset,Bool.and_eq_true,decide_eq_true_eq] at h
  split at h
  · rename_i ht
    cases h
    exact ⟨ht.1.1,ht.1.2,by omega,by omega,by omega⟩
  · contradiction

def code (b : ByteArray) (l : Layout) : Memory := fun a => do
  let i ← l.segments.findSome? (fun g => offset g a)
  let x ← b.data[i]?
  return x.toBitVec

def matchesAt (m : Memory) (pc : Address) : List Word8 → Bool
  | [] => true
  | b :: bs => m pc == some b && matchesAt m (pc+1) bs

theorem checked {m pc bs} (h : matchesAt m pc bs = true) : BytesAt m pc bs := by
  induction bs generalizing pc with
  | nil => trivial
  | cons b bs ih =>
    simp only [matchesAt,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨h.1,ih h.2⟩

def accepts (b : ByteArray) (l : Layout) (sites : List Site) :=
  sites.all fun i => matchesAt (code b l) i.pc i.bytes

/-- A file-backed initial fetch. Later writes still require frame proofs. -/
theorem fetch_file {b l sites} {m : Memory} (h : accepts b l sites = true)
    (loaded : ∀ a w, code b l a = some w → m a = some w)
    {i : Site} (hi : i ∈ sites) : fetch m i.pc = .ok i.packet := by
  have bytes : BytesAt (code b l) i.pc i.bytes := checked (List.all_eq_true.mp h i hi)
  apply i.cert.fetch_ok _ i.short
  generalize i.pc = pc, i.bytes = bs at bytes ⊢
  induction bs generalizing pc with
  | nil => trivial
  | cons x xs ih => exact ⟨loaded _ _ bytes.1,ih _ bytes.2⟩

def checkFile (path fmt : String) (base entry : Nat) (sites : List Site) : IO Unit := do
  let file ← IO.FS.readBinFile path
  let some layout := parse file fmt base | throw (IO.userError "unsupported image")
  unless layout.entry == entry && accepts file layout sites do
    throw (IO.userError "file entry or checked site mismatch")
  IO.println s!"Lean checked {sites.length} sites against the {fmt} input"

#print axioms fetch_file
end Ax86.Image

namespace Ax86
theorem BytesAt.takeBytes {m a bs} (h : BytesAt m a bs) (n : Nat) :
    BytesAt m a (bs.take n) := by
  induction n generalizing bs a with
  | zero => simp [BytesAt]
  | succ n ih =>
    cases bs with
    | nil => trivial
    | cons b bs => exact ⟨h.1,ih h.2⟩

theorem BytesAt.slice {m a bs} (h : BytesAt m a bs) (i n : Nat) :
    BytesAt m (a + BitVec.ofNat 32 i) ((bs.drop i).take n) := by
  induction i generalizing bs a with
  | zero => simpa using h.takeBytes n
  | succ i ih =>
    cases bs with
    | nil => simp [BytesAt]
    | cons b bs =>
      rw [show a + BitVec.ofNat 32 (i+1) = a+1+BitVec.ofNat 32 i by
        rw [BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm (1 : Word32)]; rfl]
      exact ih h.2

theorem Image.loaded_block {b l pc bs} {m : Memory}
    (checkedBytes : Image.matchesAt (Image.code b l) pc bs = true)
    (loaded : ∀ a w, Image.code b l a = some w → m a = some w) : BytesAt m pc bs := by
  have bytes := Image.checked checkedBytes
  clear checkedBytes
  induction bs generalizing pc with
  | nil => trivial
  | cons x xs ih => exact ⟨loaded _ _ bytes.1,ih bytes.2⟩
end Ax86
