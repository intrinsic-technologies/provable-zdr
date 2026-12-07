import ProvableZdr.Gate.Contracts.Wire.WriteResumeAll
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.WriteSavedHistory
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentFrames

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire

/-- The wrapper CALL and SYSCALL of the first reply are the ones reserved by
the current wire history. Subsequent credit retries retain that SYSCALL. -/
theorem pending_write_history : PendingWriteHistory :=
  pending_write_history_of_parent_frame @childStepParentFrame

/-- The saved CALL, syscall return or credit retry all refer to this reservation. -/
theorem pending_write_outcome {h s w d u es c pre issued old ch f next b j}
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (p : PendingSend installed h ⟨s,d,u,es⟩ c w pre issued old ch f next b j) :
    WriteOutcome h pre issued ⟨s,d,u,es⟩ c ch f := by
  have mi := reached_machineInv inv
  have record := pending_write_history inv mi p step call pid nr
  cases d with
  | reply answers =>
    obtain ⟨path⟩ := record
    exact first_write_reply_outcome inv mi p path step call pid nr
  | resume tid answers =>
    obtain ⟨who,_⟩ := Contracts.Attempt.call_resume rfl call
    cases who.symm.trans pid
    exact resumed_write_call_outcome inv mi p step call nr record writeWaitDescriptorRetained_of_fds
  | _ => cases call

end ProvableZdr.Gate.Proof
