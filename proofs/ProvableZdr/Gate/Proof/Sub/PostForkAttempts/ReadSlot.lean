import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWaitSource
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadWindow

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Every accepted reply or resume outside a PID-1 descriptor operation preserves the
parent's descriptors. Each prefix supplies the backing for its own installed slots. -/
theorem descriptorFrame : Pid1OpenSites.Pid1FdsFrame :=
  fun inv mi => KernelFrame.pid1Fds_frame_at inv mi
    (KernelFrame.AllEntriesBacked.of_prefix inv.reached inv inv.sourceFacts.prefixMachine)

/-- The scalar retry's original description is still in PID 1's descriptor table.
It therefore survives recording the return and dropping the blocked wait. -/
theorem scalarReadSlot {h s w t en f addr n} (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked en (.pipeRead f addr n))
    (zero : Engine.syscallNumber en.context = 0) : Pid1DescriptorRetains s f := by
  obtain ⟨tbl,fd,ent,atTable,slot,key⟩ := Quiet.Handlers.PipeWaitSlots.parentHeads
    descriptorFrame inv inv.sourceFacts found phase (.inl zero) rfl
  exact ⟨t.fileTable,tbl,fd,ent,atTable,slot,key⟩

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
