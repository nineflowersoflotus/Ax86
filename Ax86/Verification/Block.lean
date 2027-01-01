import Ax86.Verification.Contracts

namespace Ax86

/-- Sequential symbolic contracts relate entry and exit states. -/
def BlockContract (n : Nat) (P : State → Prop) (Q : State → State → Prop) : Prop :=
  ∀ s, P s → ∃ t, runFuel n s = .ok t ∧ Q s t

theorem runFuel_append (n m : Nat) (s : State) :
    runFuel (n+m) s = (runFuel n s >>= runFuel m) := by
  induction n generalizing s with
  | zero => simp [runFuel, Bind.bind, Except.bind]
  | succ n ih =>
    rw [Nat.succ_add, runFuel, runFuel]
    cases tick s <;> simp [Bind.bind, Except.bind, ih]

theorem BlockContract.comp {n m : Nat} {P R : State → Prop}
    {Q T : State → State → Prop}
    (h₁ : BlockContract n P Q) (h₂ : BlockContract m R T)
    (bridge : ∀ s t, P s → Q s t → R t) :
    BlockContract (n+m) P (fun s u => ∃ t, Q s t ∧ T t u) := by
  intro s hp
  obtain ⟨t, ht, hq⟩ := h₁ s hp
  obtain ⟨u, hu, htu⟩ := h₂ t (bridge s t hp hq)
  exact ⟨u, by rw [runFuel_append, ht]; exact hu, t, hq, htu⟩

/-- Read-only byte footprint. No implicit no-alias assumption. -/
abbrev Memory.HasBytes := BytesAt

def Memory.Away32 (a p : Address) : Prop :=
  p ≠ a ∧ p ≠ a+1 ∧ p ≠ a+2 ∧ p ≠ a+3

theorem Memory.hasBytes_frame {m m' : Memory} {a pc : Address} {w : Word32}
    {bs : List Word8} (hw : m.write32 a w = some m')
    (h : m.HasBytes pc bs)
    (sep : ∀ i, i < bs.length → Away32 a (pc + BitVec.ofNat 32 i)) :
    m'.HasBytes pc bs := by
  induction bs generalizing pc with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨hb, hs⟩ := h
    have h0 := sep 0 (by simp)
    have ha : Away32 a pc := by simpa using h0
    refine ⟨(write32_frame hw ha.1 ha.2.1 ha.2.2.1 ha.2.2.2).trans hb, ih hs ?_⟩
    intro i hi
    have he := sep (i+1) (by simp; omega)
    have eq : pc + 1 + BitVec.ofNat 32 i = pc + BitVec.ofNat 32 (i+1) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1 : Word32)]
      rfl
    rwa [eq]

theorem Memory.write32_exists {m : Memory} {a : Address} {old : Word32}
    (h : m.read32 a = some old) (v : Word32) :
    ∃ m', m.write32 a v = some m' := by
  simp [Memory.write32, h]

/-- The fetch and dispatch separation allows symbolic local transfer proofs. -/
theorem tick_dispatch {s t : State} {p : Packet}
    (hf : fetch s.memory s.eip = .ok p) (hd : dispatch p s = .ok t) :
    tick s = .ok t := by
  unfold tick
  rw [hf]
  exact hd
end Ax86
