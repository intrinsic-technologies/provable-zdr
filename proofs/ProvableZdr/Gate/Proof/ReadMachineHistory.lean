import ProvableZdr.Gate.Contracts.Wire.ReadWaitChildFrame
import ProvableZdr.Gate.Proof.Machine.BlockedSend
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentFrames
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire CallSetup

/-- All passive decisions keep a suspended scalar read, including a reply
or resume for the outstanding child while PID 1's context is hidden. -/
theorem read_wait_peer_frame : ReadWaitPeerFrame := by
  apply read_wait_peer_frame_of_handlers
  · intro h s w d u es task entry wait inv mi kind accepted found blocked
    rcases kind with ⟨i,rfl⟩ | ⟨tid,rfl⟩
    · exact Coverage.WaitsKept.run mi accepted _ _ _ ⟨_,found,blocked⟩
    · have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
      exact (ScheduleRows.schedule ready accepted).waits _ _ _ ⟨_,found,blocked⟩
  · intro h s w d u es task entry wait inv mi _ other step found blocked _
    refine read_wait_child_call inv mi other step found blocked ?_
    intro child hidden actor
    let e := Edge.mk s d u es
    have acting : ChildDecision e := by
      rcases actor with ⟨a,id,rfl,cur,away⟩ | ⟨id,a,rfl,away⟩
      · exact ⟨id,cur,away⟩
      · exact away
    exact (childStepHiddenParentFrame (e := e) ⟨e,0⟩ inv mi step child hidden acting).1

/-- The only site input outside the machine history is the descriptor of the
live session socket at a blocked read. -/
theorem readCallClassified_of_descriptor (retained : ReadWaitDescriptorRetained) : ReadCallClassified :=
  readCallClassified_of_peer_frame @reached_machineInv retained read_wait_peer_frame

theorem readCallClassified : ReadCallClassified :=
  readCallClassified_of_descriptor readWaitDescriptorRetained_of_fds

end ProvableZdr.Gate.Proof
