import ProvableZdr.Spec.Gate.Session

namespace ProvableZdr.Gate.Contracts.Wire
open Spec.Gate

def TerminalPhase (phase : Phase) : Prop :=
  phase = .truncating ∨ phase = .retryTruncate ∨ phase = .paused

/-- The negative completion of any frame write discards pending input,
retains the actions already issued and starts descriptor and file cleanup. -/
theorem short_write (s : Session) {f next} (phase : s.phase = .sending f next) :
    (step s (.sent false)).phase = .truncating ∧
    (step s (.sent false)).actions = s.actions ++ #[.closeRequestFds, .truncateModel] ∧
    (step s (.sent false)).pending = .empty := by
  obtain ⟨ms, ph, pending, actions⟩ := s
  cases phase
  exact ⟨rfl,rfl,rfl⟩

theorem terminal_step (s : Session) (terminal : TerminalPhase s.phase) (i : Input) :
    TerminalPhase (step s i).phase ∧ (step s i).frames = s.frames := by
  obtain ⟨ms, ph, pending, actions⟩ := s
  rcases terminal with eq | eq | eq <;> change ph = _ at eq <;> subst ph <;> cases i
  all_goals try (rename_i res; guard_hyp res : TruncateResult; cases res)
  all_goals refine ⟨by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl), ?_⟩
  all_goals first
    | rfl
    | (change (Session.frames {actions := (actions.push .wipe).push .pause}) = (Session.frames {actions})
       simp [Session.frames])
    | (change (Session.frames {actions := actions.push (.sleepFor 1000)}) = (Session.frames {actions})
       simp [Session.frames])
    | (change (Session.frames {actions := actions.push .truncateModel}) = (Session.frames {actions})
       simp [Session.frames])

/-- No later transport, clock, file, or crypto observation can start another
outbound frame after a short/error completion, even if cleanup retries forever. -/
theorem after_short_write (s : Session) {f next} (phase : s.phase = .sending f next)
    (inputs : List Input) :
    TerminalPhase (inputs.foldl step (step s (.sent false))).phase ∧
    (inputs.foldl step (step s (.sent false))).frames = s.frames := by
  have done := short_write s phase
  have stay (t : Session) (term : TerminalPhase t.phase) :
      TerminalPhase (inputs.foldl step t).phase ∧ (inputs.foldl step t).frames = t.frames := by
    induction inputs generalizing t with
    | nil => exact ⟨term, rfl⟩
    | cons i rest ih =>
      obtain ⟨nextTerm, eq⟩ := terminal_step t term i
      obtain ⟨finalTerm, finalEq⟩ := ih (step t i) nextTerm
      exact ⟨finalTerm, finalEq.trans eq⟩
  obtain ⟨term, keep⟩ := stay _ (Or.inl done.1)
  refine ⟨term, keep.trans ?_⟩
  simp [Session.frames, done.2.1]

end ProvableZdr.Gate.Contracts.Wire
