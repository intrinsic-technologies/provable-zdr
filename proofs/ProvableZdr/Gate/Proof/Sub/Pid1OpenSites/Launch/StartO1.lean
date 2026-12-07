import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartWalk
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.ReqArm

/-! # `LaunchStarting` and launch freshness with O1 discharged

O1 (`RequestWindowSite`) is `requestWindowSite_of coverage parts`. What is left: K
(`ReqEntryArrival`, `Sub.MTruncate.launchReqEntryArrival`), `parts`
(`Sub.Kept.parts_of_inv`) and the ReqEndControl main-proof premises. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup CryptoBridge

/-- `LaunchStarting` from K and the main-proof premises. -/
theorem launchStarting_ofK (K : ReqEntryArrival)
    (parts : ∀ {h s w}, Invariant installed h s w → Sub.Kept.Parts h s)
    (coverage : GateTransferCoverage) (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Receive.Pid1ReplyFrame) (resumeFrame : Receive.Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (visibleKept : Receive.Pid1VisibleKept) (machine : Receive.ReachedMachineInv)
    (cert : ImageCertificate .aesGcm) (auth : Crypto.AtCall Crypto.openOp) : LaunchStarting :=
  launchStarting_of (requestWindowSite_of coverage parts) K parts coverage onlyStart replyFrame
    resumeFrame liveFrames retAligned visibleKept machine cert auth

/-- An active attempt at the launch header is fresh, from K and the main-proof premises. -/
theorem launchFresh_ofK (K : ReqEntryArrival)
    (parts : ∀ {h s w}, Invariant installed h s w → Sub.Kept.Parts h s)
    (coverage : GateTransferCoverage) (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Receive.Pid1ReplyFrame) (resumeFrame : Receive.Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (visibleKept : Receive.Pid1VisibleKept) (machine : Receive.ReachedMachineInv)
    (cert : ImageCertificate .aesGcm) (auth : Crypto.AtCall Crypto.openOp) :
    ∀ {h s w i q}, Invariant installed h s w → Control.selected s → s.RIP = 0x400eb5 →
      Active h i q → q.pipes = #[] ∧ q.inputClosed = false :=
  launchFresh_of (requestWindowSite_of coverage parts) K parts coverage onlyStart replyFrame
    resumeFrame liveFrames retAligned visibleKept machine cert auth

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
