import ProvableZdr.Gate.Proof.Sub.KfFields.CallsReply
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Ledger

/-! # `Pid1Cases.calls_step_reply` from the source facts

A reply with PID 1 current is `active_reply`. A reply with a child current completes none of
PID 1's calls, so the PID-1 descriptor frame (`Sub.Pid1OpenSites.Pid1FdsFrame`,
`KernelFrame.pid1Fds_frame`) keeps PID 1's table across it and across every earlier child reply.
The catalog's handler frames (`HandlerTables`) state no PID-1 descriptor-table conjunct: a child's
`close`, `dup2`, `execve` or exit changes the descriptions it shares with PID 1. The earlier
machine invariants are the archived source facts (`SourceFacts.prefixMachine`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A child's reply completes none of PID 1's calls. -/
theorem noPid1FdCompletion_child {s : KernelState} {answers}
    (child : s.external.current ≠ some pid1) :
    Sub.Pid1OpenSites.NoPid1FdCompletion (.reply answers) s := by
  intro _ call _ _
  exact (child (pendingSyscall_lookup call).1).elim

end ProvableZdr.Gate.Proof.Sub.KfFields
