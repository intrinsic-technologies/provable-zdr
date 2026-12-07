import ProvableZdr.Gate.Contracts.Receive.MainStack
import ProvableZdr.Gate.Contracts.Receive.LoadCryptoStep

/-! # `Receive.LoadMainStack` from the main-stack invariant

Kept apart from `MainStack` so that `MainStack` stays outside `LoadCryptoStep`'s imports. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.Machine X86.UserProcess
open X86Proofs X86Proofs.Lift CallSetup CryptoBridge

/-- Discharges `Receive.LoadMainStack` (`0x400fb8` RSP = `0x44bfa0`). -/
theorem loadMainStack_of_premises
    (coverage : GateTransferCoverage)
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv) :
    LoadMainStack := fun inv sel pc =>
  gateMain_body_rsp coverage onlyStart replyFrame resumeFrame liveFrames retAligned
    visibleKept machine inv sel (by rw [pc]; exact ⟨by decide, by decide, by decide⟩)

end ProvableZdr.Gate.Proof.Receive
