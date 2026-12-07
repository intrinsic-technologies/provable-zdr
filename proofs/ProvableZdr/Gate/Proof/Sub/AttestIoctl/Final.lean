import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Assembly
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Session
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.KeyFinal
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce.Encoder

/-! # `AttestIoctlNsmOk` from the remaining premises

`attestIoctlNsm_of_parts` with its sources discharged: `sessionAtEncoder` (`rbx_session`),
`Nonce.nonceAtStart` (from `AttestArrival`, the challenge at `gate_main`'s ATTEST arm) and
`Key.keyAtStart`. Left: `AttestArrival`, the existing `RetryHistory`,
`DrawingOrigin`, and the main-proof theorems taken as parameters. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl
open Spec Spec.Gate LinuxUser Receive CallSetup

theorem attestIoctlNsm_of_arrival (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (coverage : GateTransferCoverage)
    (machine : ReachedMachineInv) (issued : SavedEntryIssue)
    (publicCall : Crypto.AtCall Crypto.publicOp) (secretCall : Crypto.AtCall Crypto.secretOp)
    (image : ImageCertificate .p256) (arrival : Nonce.AttestArrival)
    (retry : RetryHistory) (origin : DrawingOrigin) : AttestIoctlNsmOk MachineInv :=
  attestIoctlNsm_of_parts coverage machine issued sessionAtEncoder
    (Nonce.nonceAtStart retAligned liveFrames coverage machine arrival)
    (Key.keyAtStart retAligned liveFrames coverage publicCall secretCall image) retry origin

end ProvableZdr.Gate.Proof.Sub.AttestIoctl
