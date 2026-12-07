import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadEntry
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadConnect
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolWire
import ProvableZdr.Gate.Proof.Sub.ReadParts.MachineControl
import ProvableZdr.Gate.Proof.Sub.ReadParts.MachineFrame
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolMonitor
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolConnect
import ProvableZdr.Gate.Proof.Machine.PauseAbsorbed
import ProvableZdr.Gate.Proof.ReadMachineHistory
import ProvableZdr.Gate.Proof.ReadOutcome

/-! # The read call at the read site (`GateContract.readHeaderBody.readCall`)

`readCallOutcome_of`'s five inputs, all theorems:
* `readCallClassified` and `monitorReadyIndex`;
* `ReadSitePhase` from the walk's pending read, the saved-entry caller (`siteReadCaller_of`) and
  the connect at the record point (`sessionConnected_at_record`);
* `readReplyFrame_of` at the header-read stack pointer (`rspAtHeaderRead`);
* the successor: the control, wire, attempts and machine parts, the last with
  `read_site_unpaused_of` over the invariant's archive. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

/-- The connect at the record point. -/
theorem connectedAtRecord : ConnectedAtRecord := fun inv sel pc =>
  ReadParts.sessionConnected_at_record inv sel pc

/-- The session receives on the second socket at the read site. -/
theorem readSitePhase_holds : ReadSitePhase :=
  readSitePhase_of_record (walkGoal idleFrame readEdge_holds).2.2 (siteReadCaller_of walkPremises)
    connectedAtRecord

/-- No reached state before the read is at the terminal pause. -/
theorem readSiteUnpaused_holds : ReadParts.ReadSiteUnpaused :=
  read_site_unpaused_of fun inv => inv.sourceFacts.prefixMachine

/-- The successor invariant after the read. -/
theorem readSiteSuccessor_holds : ReadSiteSuccessor := fun inv mi site step call pid nr =>
  ⟨ReadParts.readSuccessor_control inv mi site step call pid nr,
    ReadParts.readSuccessor_wire_of readCallClassified readSitePhase_holds readReplyFrame
      rspAtHeaderRead (ReadParts.readBlockedSession_of rspAtHeaderRead) inv mi site step call pid nr,
    ReadParts.readSuccessor_attempts_of readSitePhase_holds readReplyFrame inv mi site step call pid nr,
    ReadParts.readSuccessor_machine_of rspAtHeaderRead readSiteUnpaused_holds inv mi site step call
      pid nr⟩

/-- The read call's outcome at the read site. -/
theorem readCallOutcome_holds : GateContract.ReadCallOutcome :=
  readCallOutcome_of readCallClassified ReadParts.monitorReadyIndex readSitePhase_holds
    readReplyFrame readSiteSuccessor_holds

end ProvableZdr.Gate.Proof.Pid1Entries
