import Ax86.Verification.Rules

namespace Ax86.VC

abbrev Schedule := Nat → Option Choices

/-- A path records the site visited and checks the edge against the
    actual flag completion. There is no path constructor for a gap. -/
inductive Follows : Plan → Schedule → State → List Site → State → Prop where
  | done (s pick) : Follows .done pick s [] s
  | step {s t u i k pick sites}
      (present : Site.present i s)
      (decoded : fetch s.memory s.eip = .ok i.packet)
      (retired : tick (prepare s (pick 0)) = .ok t)
      (suffix : Follows (k (taken i.packet (prepare s (pick 0))))
        (fun j => pick (j+1)) t sites u) :
      Follows (.node i k) pick s (i :: sites) u

/-- For each adversarial schedule, obtain a complete certified path,
    rather than just a successful execution on one set of flags. -/
theorem coverage {p Q s} (h : generate p Q s) (pick : Schedule) :
    ∃ sites t, Follows p pick s sites t ∧ Q t := by
  induction p generalizing s pick with
  | done => exact ⟨[],s,.done _ _,h⟩
  | blocked => exact False.elim h
  | node i k ih =>
    obtain ⟨present,choices⟩ := h
    obtain ⟨t,ht,tail⟩ := choices (pick 0)
    obtain ⟨sites,u,path,post⟩ := ih _ tail (fun j => pick (j+1))
    have fetchOK := Site.fetch present
    rw [lift_sound] at ht
    exact ⟨_,u,.step present fetchOK (tick_dispatch (s := prepare s (pick 0)) fetchOK ht)
      path,post⟩

theorem Follows.retires {p pick s sites t} (h : Follows p pick s sites t) :
    replay pick sites.length s = .ok t := by
  induction h with
  | done => rfl
  | step _ _ ok _ ih => rw [List.length_cons,replay,ok]; exact ih

/-- Symbolic summary of a straight-line packet list. A failed access
    short-circuits even if the destination would be dead at block exit. -/
def summary : List Packet → Effect
  | [] => .map Except.ok .input
  | p :: ps => .map (fun out => out.bind (fun t => Expr.eval t (summary ps))) (lift p)

theorem replay_plain (s : State) (n : Nat) :
    replay (fun _ => none) n s = runFuel n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [replay,runFuel]
    change (tick s >>= _) = _
    cases tick s with
    | error => rfl
    | ok t => exact ih t

theorem Follows.summary_ok {p s sites t} (h : Follows p (fun _ => none) s sites t) :
    Expr.eval s (summary (sites.map Site.packet)) = .ok t := by
  generalize eq : (fun _ : Nat => (none : Option Choices)) = pick at h
  induction h with
  | done => rfl
  | @step s t u i k pick sites _ dec ok _ ih =>
    subst pick
    change tick s = .ok t at ok
    have dispatchOK : dispatch i.packet s = .ok t := by
      unfold tick at ok
      rw [dec] at ok
      exact ok
    rw [List.map_cons,summary,Expr.eval,lift_sound,dispatchOK]
    exact ih rfl

theorem certified_run {p Q s} (h : generate p Q s) :
    ∃ sites t, Follows p (fun _ => none) s sites t ∧
      Expr.eval s (summary (sites.map Site.packet)) = .ok t ∧
      runFuel sites.length s = .ok t ∧ Q t := by
  obtain ⟨sites,t,path,post⟩ := coverage h (fun _ => none)
  exact ⟨sites,t,path,path.summary_ok,(replay_plain _ _).symm.trans path.retires,post⟩

#print axioms coverage
#print axioms certified_run
end Ax86.VC
