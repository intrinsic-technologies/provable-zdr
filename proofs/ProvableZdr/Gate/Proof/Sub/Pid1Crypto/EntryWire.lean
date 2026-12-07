import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.RetryAssembly
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.AttestEntry
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Final

/-! # The attestation retry history from the tag-1 arrival -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser Pid1Entries

/-- The entry witness fixes the monitor's nonce and the received challenge
at the same instruction. -/
theorem drawing_at_attest_entry : DrawingAt 0x400d32 := by
  intro h s w inv sel pc
  have arrivals : AttestArrivalAt := attestArrivalAt_of_walk fun prior =>
    walk_of_run walkPremises idleFrame readEdge_holds (Walk.run walkPremises) prior
  obtain ⟨h0,s0,w0,body,since,valid,session,_,_,state⟩ := arrivals inv sel pc
  have state0 : Control.gateByte s0 0x5510e0 = some 0 :=
    (since.static 0x5510e0 (.inr ⟨by omega,by omega⟩)).symm.trans state
  have phase0 := record_attest since.record state0
  have size : body.size = 32 := by rw [phase0] at valid; simpa [lengthOk] using valid
  have phase : (monAt installed h).session.phase = .drawing body 0 := by
    rw [session]; exact (Pid1Entries.complete_challenge phase0 size).2
  exact ⟨body,phase,challenge_of_drawing phase⟩

theorem attestRetryOrigin_proof : AttestRetryOrigin MachineInv := retryOrigin_of_entry drawing_at_attest_entry

theorem attestRetryHistory_proof : AttestRetryHistory MachineInv := AttestRetryOrigin.history attestRetryOrigin_proof

theorem attestDrawingOrigin_proof : AttestDrawingOrigin :=
  drawingOrigin_of_entry drawing_at_attest_entry Pid1Entries.challenge_of_drawing

theorem attestIoctlNsm_proof : AttestIoctlNsmOk MachineInv :=
  Sub.AttestIoctl.attestIoctlNsm_of_arrival Pid1Entries.mainStackPremises.retAligned
    Pid1Entries.mainStackPremises.liveFrames Pid1Entries.mainStackPremises.coverage
    Pid1Entries.mainStackPremises.machine GateContract.savedEntryIssue
    (Crypto.LateCalls.publicKey_of_frames Pid1Entries.mainStackPremises.liveFrames Pid1Entries.mainStackPremises.retAligned)
    Crypto.secretKeyFromBytesAtCall Crypto.p256Certificate Pid1Entries.attestArrival_holds attestRetryHistory_proof
    attestDrawingOrigin_proof

end ProvableZdr.Gate.Proof.Pid1Crypto
