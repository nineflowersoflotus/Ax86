import Ax86.Semantics.Program

namespace Ax86

inductive Exit where
  | stopped
  | exhausted
  | unsupported (opcode : Word8)
  | unsupportedFP (reason : X87.Limit)
  | unresolved (cc : BitVec 4)
  | fault (cause : Fault)
  deriving Repr

def classify : Fault → Exit
  | .decode (.unsupported op) => .unsupported op
  | .fpUnsupported why => .unsupportedFP why
  | .undefinedCondition cc => .unresolved cc
  | e => .fault e

structure Trace where
  /-- Pre-states of retired instructions in order. Faulting instructions do not retire. -/
  history : List State
  finalState : State
  reason : Exit

def Trace.prepend (t : Trace) (s : State) : Trace := { t with history := s :: t.history }

/-- Check the stop predicate before fetching, including on the last fuel boundary. -/
def runUntil (stop : State → Bool) : Nat → State → Trace
  | 0, s => ⟨[], s, if stop s then .stopped else .exhausted⟩
  | n+1, s =>
    if stop s then ⟨[], s, .stopped⟩ else
    match tick s with
    | .error e => ⟨[], s, classify e⟩
    | .ok t => (runUntil stop n t).prepend s

def runTo (addr : Address) := runUntil (fun s => s.eip == addr)

/-- Every edge retires exactly one instruction. -/
inductive Path : State → List State → State → Prop
  | refl (s) : Path s [] s
  | step {s t u xs} : tick s = .ok t → Path t xs u → Path s (s :: xs) u

def Reachable (s t : State) := ∃ xs, Path s xs t

theorem Path.exactFuel {s t xs} (h : Path s xs t) :
    runFuel xs.length s = .ok t := by
  induction h with
  | refl => rfl
  | step he _ ih => simp only [List.length_cons, runFuel, he]; exact ih

theorem bounded_path {n s t} (h : runFuel n s = .ok t) :
    ∃ xs, xs.length = n ∧ Path s xs t := by
  induction n generalizing s with
  | zero => cases h; exact ⟨[], rfl, .refl _⟩
  | succ n ih =>
    rw [runFuel] at h
    cases he : tick s with
    | error e => rw [he] at h; contradiction
    | ok v =>
      rw [he] at h
      obtain ⟨xs, len, hp⟩ := ih h
      exact ⟨s :: xs, by simp [len], .step he hp⟩

theorem trace_spec (stop : State → Bool) (fuel : Nat) (s : State) :
    let t := runUntil stop fuel s
    Path s t.history t.finalState ∧ t.history.length ≤ fuel ∧
    (∀ r ∈ t.history, stop r = false) ∧
    (t.reason = .stopped ↔ stop t.finalState = true) := by
  induction fuel generalizing s with
  | zero => cases hs : stop s <;> simp [runUntil, hs, Path.refl]
  | succ n ih =>
    cases hs : stop s with
    | true => simp [runUntil, hs, Path.refl]
    | false =>
      cases he : tick s with
      | error e =>
        have ne : classify e ≠ .stopped := by unfold classify; split <;> simp
        simp [runUntil, hs, he, Path.refl, ne]
      | ok v =>
        obtain ⟨hp, hn, early, endp⟩ := ih v
        simp only [runUntil, hs, he, Bool.false_eq_true, if_false, Trace.prepend]
        refine ⟨.step he hp, Nat.succ_le_succ hn, ?_, endp⟩
        intro r hr
        rcases List.mem_cons.mp hr with h | h
        · exact h.symm ▸ hs
        · exact early r h

theorem runTo_sound (pc : Address) (n : Nat) (s : State)
    (h : (runTo pc n s).reason = .stopped) :
    let t := runTo pc n s
    runFuel t.history.length s = .ok t.finalState ∧ t.finalState.eip = pc := by
  obtain ⟨hp, _, _, hh⟩ := trace_spec (fun v => v.eip == pc) n s
  exact ⟨hp.exactFuel, eq_of_beq (hh.mp h)⟩
end Ax86
