import Lean
import ProvableZdr.Spec.Gate.Session
import ProvableZdr.Gate.ChildControl
import ProvableZdr.Gate.Frozen

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate

def waitReply (s : Session) (keys : Keys) (i atNs : Nat) (f : Frame) : Session :=
  {s with phase := .waitingToReply keys i atNs f,
          actions := ((s.actions.push .closeRequestFds).push .scrubCrypto).push (.sleepUntil atNs)}

/- Refer to the frozen legacy module's private evaluator in intermediate
equations. Public conclusions use its exported step function. -/
open Lean in
local macro "sessionFn%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId)))

private theorem failed_plan (s : Session) (keys : Keys) (i replyAt : Nat) (f : Frame)
    (sealed : sealRep keys i (frameOf .notStarted .empty) = some f) :
    (sessionFn% noChild) s keys i replyAt = waitReply s keys i replyAt f := by
  change (match sealRep keys i (frameOf .notStarted .empty) with
    | none => (sessionFn% pause) ((sessionFn% emit) s .closeRequestFds)
    | some frame => waitReply s keys i replyAt frame) = _
  rw [sealed]

private theorem wait_drain (fuel : Nat) (s : Session) (keys : Keys) (i replyAt : Nat) (f : Frame) :
    (sessionFn% drain) fuel (waitReply s keys i replyAt f) = waitReply s keys i replyAt f := by
  cases fuel <;> rfl

/-- Failed preparation skips the fork when both deadlines fit. The monitor
closes the request descriptors, scrubs, and waits with the sealed empty N. -/
theorem prepared_failure_before_release (s : Session) (keys : Keys) (i t killAt replyAt : Nat) (f : Frame)
    (phase : s.phase = .starting keys i) (times : requestDeadlines t s.lifetimeMs = some (killAt, replyAt))
    (sealed : sealRep keys i (frameOf .notStarted .empty) = some f) :
    step s (.prepareFailed t) = waitReply s keys i replyAt f := by
  have advance : (sessionFn% advance) s (.prepareFailed t) = (sessionFn% noChild) s keys i replyAt := by
    conv =>
      lhs
      rw [sessionFn% advance.eq_def, phase]
      dsimp (config := { zeta := false }) only
    rw (config := {occs := .pos [1]}) [times]
  unfold step
  rw [advance, failed_plan s keys i replyAt f sealed, wait_drain]

/-- At either preparation outcome an unrepresentable absolute deadline starts
terminal cleanup before a fork or reply can be requested. -/
theorem overflow_before_fork (s : Session) (keys : Keys) (i t : Nat)
    (phase : s.phase = .starting keys i) (overflow : requestDeadlines t s.lifetimeMs = none)
    (input : Input) (atClock : input = .startTime t ∨ input = .prepareFailed t) :
    step s input = {s with
      phase := .truncating
      pending := .empty
      actions := s.actions ++ (#[.closeRequestFds, .truncateModel] : Array Action)} := by
  have advance : (sessionFn% advance) s input = (sessionFn% pause) s := by
    rcases atClock with rfl | rfl
    all_goals
      conv =>
        lhs
        rw [sessionFn% advance.eq_def, phase]
        dsimp (config := { zeta := false }) only
      rw (config := {occs := .pos [1]}) [overflow]
  have drain (fuel : Nat) : (sessionFn% drain) fuel ((sessionFn% pause) s) = (sessionFn% pause) s := by
    cases fuel <;> rfl
  unfold step
  rw [advance, drain]
  rfl

/-- On a negative fork return the monitor records descriptor close and crypto
scrub actions, then waits for release with the sealed empty N frame. -/
theorem failed_fork_before_release (s : Session) (keys : Keys) (i killAt replyAt : Nat) (f : Frame)
    (sealed : sealRep keys i (frameOf .notStarted .empty) = some f) :
    step {s with phase := .forking keys i killAt replyAt} (.forkResult false) = waitReply s keys i replyAt f := by
  let forking := {s with phase := Phase.forking keys i killAt replyAt}
  have fork : (sessionFn% advance) forking (.forkResult false) = waitReply s keys i replyAt f :=
    failed_plan forking keys i replyAt f sealed
  change step forking _ = _
  unfold step
  rw [fork, wait_drain]

end ProvableZdr.Gate.Proof
