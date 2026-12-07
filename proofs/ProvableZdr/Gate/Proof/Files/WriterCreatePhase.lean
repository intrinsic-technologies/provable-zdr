import ProvableZdr.Spec.Gate.Session

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate
set_option maxRecDepth 8192

/-- Every history without a successful creating open stays in these phases.
The terminal phases can also occur later.
For a pending send, its continuation determines the next reachable phase. -/
def BeforeModelCreated : Phase → Prop
  | .attest | .drawing .. | .nsm _ | .load _ | .creating .. | .truncating | .retryTruncate | .paused => True
  | .sending _ next => BeforeModelCreated next
  | _ => False

local syntax "sessionFn%" ident : term
local macro_rules
  | `(sessionFn% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId)))
local syntax "open_session_fn " ident : tactic
local macro_rules
  | `(tactic| open_session_fn $n:ident) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId))))

private theorem dispatch {s : Session} (f : Frame) (old : BeforeModelCreated s.phase) :
    BeforeModelCreated ((sessionFn% dispatch) s f).phase := by
  open_session_fn dispatch
  repeat' first | exact old | exact True.intro | (exfalso; solve | simp_all only [BeforeModelCreated]) | split

private theorem drain (n) (s : Session) (old : BeforeModelCreated s.phase) :
    BeforeModelCreated ((sessionFn% drain) n s).phase := by
  induction n generalizing s with
  | zero => exact old
  | succ n ih =>
    open_session_fn drain
    dsimp only [Id.run,pure,bind]
    split
    · exact old
    · split
      · trivial
      · split
        · exact old
        · exact ih _ (dispatch _ old)

private theorem advance (s : Session) (i : Input) (old : BeforeModelCreated s.phase)
    (missing : ∀ kw keys, s.phase = .creating kw keys → i ≠ .fileResult true) :
    BeforeModelCreated ((sessionFn% advance) s i).phase := by
  open_session_fn advance
  split
  all_goals try exact old
  all_goals try exact True.intro
  all_goals try (exfalso; solve | simp_all only [BeforeModelCreated])
  all_goals try solve | exact (missing _ _ (by assumption) (by assumption)).elim
  case h_10 =>
    rename_i f cont eq
    have later : BeforeModelCreated cont := by simpa only [eq,BeforeModelCreated] using old
    cases cont <;> first | exact later | exact True.intro
  all_goals repeat' first | exact True.intro | split
  all_goals simp_all [BeforeModelCreated]

/-- The session can leave the pre-create phases only on a successful
file-result input while it is waiting for the creating open. -/
theorem before_model_created_step {s : Session} (i : Input) (old : BeforeModelCreated s.phase)
    (missing : ∀ kw keys, s.phase = .creating kw keys → i ≠ .fileResult true) :
    BeforeModelCreated (step s i).phase := drain _ _ (advance _ _ old missing)

end ProvableZdr.Gate.Proof.Files
