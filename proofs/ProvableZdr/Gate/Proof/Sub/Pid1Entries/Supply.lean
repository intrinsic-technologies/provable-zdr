import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Assembly
import ProvableZdr.Gate.Proof.Skeleton.Pid1Frames
import ProvableZdr.Gate.Census.OnlyStartMain
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Proof.Sub.ReadParts.MachineFrame

/-! # The main proof's suppliers of the assembly's premises

Each premise of `Assembly.lean` that the main proof already states as a theorem, taken from the module
that proves it (none of them is `Skeleton.ZdrInstance`), and `ReadEdge` from them. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

theorem reachedMachine : Receive.ReachedMachineInv := fun inv => reached_machineInv inv

/-- The eight premises of `Receive.gateMain_body_rsp`, as `ZdrInstance` supplies them. -/
theorem mainStackPremises : MainStackPremises where
  coverage := Coverage.gateTransferCoverage_local
  onlyStart := Census.pid1OnlyStartEntersMain_of_coverage Coverage.gateTransferCoverage_local
    Receive.pid1VisibleKept_closed reachedMachine
  replyFrame := Pid1Phase.reply
  resumeFrame := Pid1Phase.resume
  liveFrames := ZdrInstance.pid1LiveFramesOwn
  retAligned := ZdrInstance.pid1RetAlignedOwn
  visibleKept := Receive.pid1VisibleKept_closed
  machine := reachedMachine

/-- The stack pointer at the issuing header read, in the spelling. -/
theorem rspAtHeaderRead : ReadParts.RspAtHeaderRead := fun inv _ _ _ split sel pc =>
  rspAtHeaderRead_of mainStackPremises inv split sel pc

/-- The control part of the read successor. -/
theorem readSiteControl : ReadSiteControl := fun inv mi site step call pid nr =>
  ReadParts.readSuccessor_control inv mi site step call pid nr

/-- The BSS frame of the read. -/
theorem readBssFrame : ReadBssFrame := fun inv mi site step call pid nr =>
  ReadParts.readBssFrame_of rspAtHeaderRead inv mi site step call pid nr

/-- The placement of the read buffer. -/
theorem readSiteBuffer : ReadSiteBuffer := fun inv site call pid nr =>
  ReadParts.readSite_buffer_bss rspAtHeaderRead inv site call pid nr

/-- The kernel frame of PID 1's read at the read site. -/
theorem readReplyFrame : ReadReplyFrame := ReadParts.readReplyFrame_of rspAtHeaderRead

/-- One PID-1 read at the read site, as the walk consumes it. -/
theorem readEdge_holds : ReadEdge :=
  readEdge_of_frames readCallClassified readReplyFrame readSiteControl readBssFrame readSiteBuffer
    mainStackPremises

end ProvableZdr.Gate.Proof.Pid1Entries
