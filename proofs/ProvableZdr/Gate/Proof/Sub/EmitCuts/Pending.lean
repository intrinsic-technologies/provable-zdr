import ProvableZdr.Gate.Proof.Sub.EmitCuts.WaitReturn
import ProvableZdr.Gate.Proof.Sub.EmitCuts.RetryEffect
import ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupWire
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostFork

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs Cleanup

/-- The terminal wait and kill either preserve the session or feed a single
waitError/fatal input for the active attempt. -/
theorem childPending {h s w d u es} (inv : Invariant installed h s w)
    (returned : ChildReturn h ⟨s,d,u,es⟩) : SendPendingCut installed (h ++ [⟨s,d,u,es⟩]) := by
  let e : Edge := ⟨s,d,u,es⟩
  have snoc : monAt installed (h ++ [e]) =
      {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
    simp [monAt,monitor,List.foldl_append]
  intro _
  change (monAt installed (h ++ [e])).session.pending.size < 8
  rw [snoc]
  cases returned with
  | kill seen stream log =>
    obtain ⟨i,q,active,row,mon⟩ := observe_cleanup_kill_return inv seen stream (nsm_silent log)
    change (observe installed (monAt installed h) _).session.pending.size < 8
    rw [show observe installed (monAt installed h) e = _ from mon]
    split
    · exact HandlerWalks.pending_of_session (input := some .fatal) inv ⟨active,row⟩ rfl
        (by intro x eq; cases eq; exact .fatal)
    · exact HandlerWalks.pending_of_active inv ⟨active,row⟩
  | waitError seen negative active row _ stream log =>
    have mon := observe_cleanup_wait_error active row stream (nsm_silent log) seen negative
    change (observe installed (monAt installed h) _).session.pending.size < 8
    rw [show observe installed (monAt installed h) e = _ from mon]
    exact HandlerWalks.pending_of_session (input := some .waitError) inv ⟨active,row⟩ rfl
      (by intro x eq; cases eq; exact .waitError)
  | collected seen active row child target flags copied stream log =>
    have mon := observe_cleanup_wait_success active row child stream (nsm_silent log) seen target flags copied
    change (observe installed (monAt installed h) _).session.pending.size < 8
    rw [show observe installed (monAt installed h) e = _ from mon]
    exact HandlerWalks.pending_of_active inv ⟨active,row⟩

/-- Truncation preserves the pending bytes of a truncating session. On first
entry it processes a fatal input, which clears the pending bytes. -/
private theorem pendingAtOpen {h s w e dest actions} (inv : Invariant installed h s w)
    (retry : (monAt installed h).session.phase ≠ .retryTruncate)
    (paused : (monAt installed h).session.phase ≠ .paused)
    (obs : RetryObservation .truncating e dest actions) (late : dest = .paused ∨ dest = .retryTruncate) :
    SendPendingCut installed (h ++ [e]) := by
  let a := monAt installed h
  let start : Monitor := {a with session := {a.session with
    phase := .truncating
    pending := .empty
    actions := a.session.actions ++ #[.closeRequestFds,.truncateModel]}}
  have snoc : monAt installed (h ++ [e]) = {observe installed a e with pos := a.pos + 1} := by
    simp [a,monAt,monitor,List.foldl_append]
  intro _
  rw [snoc]
  cases obs with
  | quiet => rcases late with eq | eq <;> cases eq
  | failed silent log call flags name neg err =>
    by_cases ph : a.session.phase = .truncating
    · rw [observe_truncate_retry ph silent (nsm_silent log) call flags name neg err]
      exact inv.endpoint.memory.sendPending (by change ¬ Contracts.Wire.Receiving a.session.phase; rw [ph]; intro r; cases r)
    · rw [observe_first_truncate silent (nsm_silent log) call flags ph retry paused,
          observe_truncate_retry (a := start) rfl silent (nsm_silent log) call flags name neg err]
      exact (by decide : 0 < 8)
  | finished silent log call flags name done =>
    by_cases ph : a.session.phase = .truncating
    · rw [observe_truncate_finished ph silent (nsm_silent log) call flags name done]
      exact inv.endpoint.memory.sendPending (by change ¬ Contracts.Wire.Receiving a.session.phase; rw [ph]; intro r; cases r)
    · rw [observe_first_truncate silent (nsm_silent log) call flags ph retry paused,
          observe_truncate_finished (a := start) rfl silent (nsm_silent log) call flags name done]
      exact (by decide : 0 < 8)

theorem openPending {h s w u es c a} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply a) = .next u es) (seen : (Edge.mk s (.reply a) u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 2) (ptr : c.args.arg1 = 0x4070ef) (flags : c.args.arg2 = 0x80201)
    (mode : (Syscalls.Files.Open.Arguments.decode c.args).toRequest.mode = 0)
    (retry : (monAt installed h).session.phase ≠ .retryTruncate) (paused : (monAt installed h).session.phase ≠ .paused) :
    SendPendingCut installed (h ++ [⟨s,.reply a,u,es⟩]) := by
  rcases truncate_reply_observation inv step seen pid nr ptr flags (truncate_arguments ptr flags mode)
    (fun _ _ _ => mi.file7.metadataContents) with obs | obs
  · exact pendingAtOpen inv retry paused obs (.inl rfl)
  · exact pendingAtOpen inv retry paused obs (.inr rfl)

theorem pendingOfCut {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (issued : IssuedCall h ⟨s,d,u,es⟩ c)
    (cut : EmissionCut h ⟨s,d,u,es⟩) : SendPendingCut installed (h ++ [⟨s,d,u,es⟩]) := by
  cases cut with
  | child returned => exact childPending inv returned
  | openModel seen who nr ptr flags mode retry paused _ =>
    exact openPending inv mi step seen who nr ptr flags mode retry paused
  | retry packet phase remaining _ =>
    exact (retryEffect inv mi step issued packet phase remaining).pending

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
