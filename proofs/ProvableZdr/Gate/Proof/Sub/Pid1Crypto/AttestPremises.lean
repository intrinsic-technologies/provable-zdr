import ProvableZdr.Gate.Proof.AttestMachineCensus
import ProvableZdr.Gate.Proof.AttestCensus
import ProvableZdr.Gate.Proof.AttestMonitorPremises
import ProvableZdr.Gate.Proof.AttestReturnPremises
import ProvableZdr.Gate.Proof.AttestBufferCuts
import ProvableZdr.Gate.Proof.AttestReturnFrame
import ProvableZdr.Gate.Contracts.Wire.AttestLiveReturn

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls Contracts.Wire
  CallSetup X86 X86Proofs X86.UserProcess

/-!
These adapters isolate the ATTEST leaves from the structural carriers.  Each
argument is the exact premise consumed by the corresponding generic proof.
They keep the ATTEST proofs decoupled from the PID-1 history and operand
carriers.
-/

theorem attestCensus_of_region
    (coverage : CallSetup.GateTransferCoverage)
    (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Receive.Pid1ReplyFrame)
    (resumeFrame : Receive.Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn)
    (retAligned : Receive.Pid1RetAlignedOwn)
    (visibleKept : Receive.Pid1VisibleKept)
    (machine : Receive.ReachedMachineInv) :
    AttestSiteSteps MachineInv :=
  attest_census_of_region coverage onlyStart replyFrame resumeFrame liveFrames retAligned
    visibleKept machine

end ProvableZdr.Gate.Proof.Pid1Crypto
