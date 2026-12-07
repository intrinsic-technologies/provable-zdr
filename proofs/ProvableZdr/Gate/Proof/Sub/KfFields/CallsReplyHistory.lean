import ProvableZdr.Gate.Proof.Sub.KfFields.CallsReplySource
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser

/-- Replay descriptor backing up to each child reply, including the current edge. -/
theorem calls_reply_of_history {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (archive : ∀ e ∈ h, MachineInv e.before)
    (step : Engine.step P s (.reply answers) = .next u es) : Pid1CallFds u := by
  refine ParentSession.calls_step_reply_of_archived_tables inv mi archive ?_ step
  intro pre k q next a events prior machine earlier off reply
  exact KernelFrame.pid1Fds_frame_at prior machine
    (KernelFrame.AllEntriesBacked.of_prefix prior.reached prior earlier) reply
    (.inl ⟨a, rfl⟩) (noPid1FdCompletion_child off)

end ProvableZdr.Gate.Proof.Sub.KfFields
