import ProvableZdr.Gate.Proof.WriteKernelHistory
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire CallSetup

/-- The saved-entry census identifies the reserved SYSCALL and the kernel
resume rule preserves the selection before the first reply. The child
frame is the remaining input to the wrapper's register-only prologue. -/
theorem pending_write_history_of_parent_frame
    (frame : ∀ {h w} {e : Edge} {ctx : Machine.ThreadContext} (f : CallFrame),
      Invariant installed h e.before w → MachineInv e.before →
      Engine.step P e.before e.decision = .next e.after e.events → outstandingChild h ≠ none →
      Control.scrubContext e.before = some ctx → WrapperPeer f e) : PendingWriteHistory :=
  pending_write_history_of_kernel (savedEntryIssue_of_machine @reached_machineInv) @frame @Pid1Phase.resume_kept

end ProvableZdr.Gate.Proof
