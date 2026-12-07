import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.KeyAtStart
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.SeedRecord
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.SeedDrawn
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.ReturnOrigin

/-! # `KeyAtStart` from its parts

`key_at_start` (pk half) with `pairAtRecord`, `seedDrawn`, `descriptorAt` (seed half) and
`r12AtCopies` and `attestReturnOrigin`. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
open Spec Spec.Gate LinuxUser CallSetup

theorem keyAtStart (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (coverage : GateTransferCoverage)
    (publicCall : Crypto.AtCall Crypto.publicOp)
    (secretCall : Crypto.AtCall Crypto.secretOp) (image : ImageCertificate .p256) : KeyAtStart :=
  key_at_start retAligned liveFrames publicCall image
    (pairAtRecord retAligned liveFrames r12AtCopies)
    (seedDrawn retAligned liveFrames coverage attestReturnOrigin secretCall image) (descriptorAt coverage)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
