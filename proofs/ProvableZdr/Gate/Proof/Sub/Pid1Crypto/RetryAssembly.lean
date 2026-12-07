import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.RetryHeadOrigin
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.AttestPremises
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Supply
import ProvableZdr.Gate.Proof.Crypto.LateCallProofs

/-! # The attestation loop with the measured machine and crypto contracts -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser CallSetup Receive

private abbrev premises := Pid1Entries.mainStackPremises

theorem retry_census : AttestSiteSteps MachineInv :=
  attestCensus_of_region premises.coverage premises.onlyStart premises.replyFrame premises.resumeFrame
    premises.liveFrames premises.retAligned premises.visibleKept premises.machine

theorem last_draw_head : LastDrawCompletionHead :=
  last_draw_completion_head premises.coverage premises.onlyStart premises.replyFrame premises.resumeFrame
    premises.liveFrames premises.retAligned premises.visibleKept premises.machine GateContract.savedEntryIssue retry_census

private theorem publicCall : Crypto.AtCall Crypto.publicOp :=
  Crypto.LateCalls.publicKey_of_frames premises.liveFrames premises.retAligned

theorem retryHeadOrigin_proof : RetryHeadOrigin :=
  retry_head_origin Sub.Pid1Stack.handlers premises.machine premises.coverage premises.visibleKept
    premises.liveFrames premises.retAligned retry_census last_draw_head Crypto.p256Certificate
    Crypto.secretKeyFromBytesAtCall publicCall

theorem acceptOrigin_proof : AcceptOrigin :=
  accept_origin Sub.Pid1Stack.handlers premises.machine premises.coverage premises.visibleKept
    premises.liveFrames premises.retAligned retry_census (LastDrawCompletionHead.to_head last_draw_head)
    Crypto.p256Certificate Crypto.secretKeyFromBytesAtCall

theorem drawStartOrigin_of_entry (entry : DrawingAt 0x400d32) : DrawStartOrigin :=
  draw_start_origin Sub.Pid1Stack.handlers premises.machine premises.coverage premises.visibleKept
    premises.liveFrames premises.retAligned retry_census (LastDrawCompletionHead.to_head last_draw_head) entry

theorem retryOrigin_of_entry (entry : DrawingAt 0x400d32) : AttestRetryOrigin MachineInv :=
  attest_retry_origin_of_loop (drawStartOrigin_of_entry entry) retryHeadOrigin_proof acceptOrigin_proof
    (LastDrawCompletionHead.to_head last_draw_head)
    (ioctl_completion_accept premises.coverage premises.onlyStart premises.replyFrame premises.resumeFrame
      premises.liveFrames premises.retAligned premises.visibleKept premises.machine GateContract.savedEntryIssue retry_census)

theorem drawingOrigin_of_entry (entry : DrawingAt 0x400d32)
    (challengeAt : ∀ {h : List Edge} {nonce}, (monAt installed h).session.phase = .drawing nonce 0 →
      challenge (rxAt installed h) = some nonce) : AttestDrawingOrigin := by
  intro h s w nonce inv phase
  exact ⟨no_draws_at_attempt_zero Sub.Pid1Stack.handlers premises.machine premises.coverage premises.visibleKept
      premises.liveFrames premises.retAligned retry_census (LastDrawCompletionHead.to_head last_draw_head)
      (drawing_at_setup premises.coverage premises.machine entry) inv phase,challengeAt phase⟩

end ProvableZdr.Gate.Proof.Pid1Crypto
