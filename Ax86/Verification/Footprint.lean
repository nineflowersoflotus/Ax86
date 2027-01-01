import Ax86.Verification.Flow

namespace Ax86.VC

abbrev Region := Address → Prop
def region (a : Address) (n : Nat) : Region := fun p =>
  ∃ i : Nat, i < n ∧ p = a + BitVec.ofNat 32 i

def word (a : Address) : Region := fun p => ¬ Memory.Away32 a p

def Frame (r : Region) (m n : Memory) := ∀ p, ¬ r p → n p = m p

theorem Frame.join {a b m n t} (h : Frame a m n) (k : Frame b n t) :
    Frame (fun p => a p ∨ b p) m t := by
  intro p hp
  exact (k p (fun hb => hp (.inr hb))).trans (h p (fun ha => hp (.inl ha)))

theorem Frame.store {m n : Memory} {a v} (h : m.write32 a v = some n) :
    Frame (word a) m n := by
  intro p hp
  have e : Memory.Away32 a p := Classical.byContradiction hp
  exact Memory.write32_frame h e.1 e.2.1 e.2.2.1 e.2.2.2

def Outside (r : Region) (a : Address) (n : Nat) :=
  ∀ i : Nat, i < n → ¬ r (a + BitVec.ofNat 32 i)

theorem Frame.code {r m n a bs} (h : Frame r m n) (bytes : BytesAt m a bs)
    (sep : Outside r a bs.length) : BytesAt n a bs := by
  induction bs generalizing a with
  | nil => trivial
  | cons b tail ih =>
    obtain ⟨head,rest⟩ := bytes
    have ha : ¬ r a := by simpa using sep 0 (by simp)
    refine ⟨(h a ha).trans head, ih rest ?_⟩
    intro i hi
    have eq : a+1+BitVec.ofNat 32 i = a+BitVec.ofNat 32 (i+1) := by
      rw [BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm (1 : Word32)]; rfl
    rw [eq]
    exact sep (i+1) (by simp [hi])

theorem Frame.read {r m n a} (h : Frame r m n)
    (sep : ∀ p, word a p → ¬ r p) : n.read32 a = m.read32 a := by
  have he (p) (hp : word a p) := h p (sep p hp)
  simp only [Memory.read32,he a (by simp [word,Memory.Away32]),
    he (a+1) (by simp [word,Memory.Away32]),he (a+2) (by simp [word,Memory.Away32]),
    he (a+3) (by simp [word,Memory.Away32])]

structure Permissions where
  readable : Region
  writable : Region
  executable : Region

def Permissions.flat : Permissions := ⟨fun _ => True,fun _ => True,fun _ => True⟩
def Allowed (r : Region) (a : Address) := ∀ p, word a p → r p

/-- An optional policy over flat data accesses. No page-fault emulation. -/
def CheckedWrite (perm : Permissions) (m n : Memory) (a v : Word32) :=
  Allowed perm.writable a ∧ m.write32 a v = some n

theorem flat_write (m n : Memory) (a v) :
    CheckedWrite .flat m n a v ↔ m.write32 a v = some n :=
  ⟨And.right,fun h => ⟨fun _ _ => trivial,h⟩⟩

macro "ax86_separate" : tactic =>
  `(tactic| (intro p; unfold Ax86.VC.word Ax86.Memory.Away32; bv_decide))

#print axioms Frame.code
end Ax86.VC
