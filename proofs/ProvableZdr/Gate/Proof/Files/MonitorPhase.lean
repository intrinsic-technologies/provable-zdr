import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

set_option maxRecDepth 4096

/-- These phases can follow a launch. A partially sent frame inherits the
restriction on its continuation, including replies that return to ready. -/
def PostLaunch : Phase → Prop
  | .ready .. | .starting .. | .forking .. | .waitingToKill .. | .collecting .. |
    .waitingToReply .. | .truncating | .retryTruncate | .paused => True
  | .sending _ continuation => PostLaunch continuation
  | _ => False

local syntax "sessionPrivate%" ident : term
local macro_rules
  | `(sessionPrivate% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId)))
local syntax "unfold_session " ident : tactic
local macro_rules
  | `(tactic| unfold_session $n:ident) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId))))

private theorem seal_post (s keys i expiry ending out) :
    PostLaunch ((sessionPrivate% sealBeforeSleep) s keys i expiry ending out).phase := by
  unfold_session sealBeforeSleep
  split <;> trivial

private theorem no_child_post (s keys i expiry) :
    PostLaunch ((sessionPrivate% noChild) s keys i expiry).phase := seal_post ..

private theorem dispatch_post {s : Session} (f : Frame) (old : PostLaunch s.phase) :
    PostLaunch ((sessionPrivate% dispatch) s f).phase := by
  unfold_session dispatch
  repeat' first | exact old | trivial | split
  all_goals simp_all [PostLaunch]

private theorem drain_post (n : Nat) (s : Session) (old : PostLaunch s.phase) :
    PostLaunch ((sessionPrivate% drain) n s).phase := by
  induction n generalizing s with
  | zero => exact old
  | succ n ih =>
    unfold_session drain
    dsimp only [Id.run,pure,bind]
    split
    · exact old
    · split
      · trivial
      · split
        · exact old
        · exact ih _ (dispatch_post _ old)

private theorem advance_post (s : Session) (i : Input) (old : PostLaunch s.phase) :
    PostLaunch ((sessionPrivate% advance) s i).phase := by
  unfold_session advance
  split
  all_goals try exact old
  all_goals try (exact True.intro)
  all_goals try (exfalso; solve | simp_all only [PostLaunch])
  case h_10 =>
    rename_i f cont eq
    have later : PostLaunch cont := by simpa only [eq,PostLaunch] using old
    cases cont <;> first | exact later | exact True.intro
  case h_19 => split <;> exact True.intro
  case h_20 => split <;> first | exact no_child_post .. | exact True.intro
  case h_21 => exact no_child_post ..
  case h_23 => split <;> first | exact old | exact True.intro
  case h_24 => exact seal_post ..
  case h_25 =>
    split
    · exact old
    · unfold_session sendFrame
      split <;> exact True.intro

theorem session_post_launch {s : Session} (input : Input) (old : PostLaunch s.phase) :
    PostLaunch (step s input).phase := drain_post _ _ (advance_post s input old)

end ProvableZdr.Gate.Proof.Files
