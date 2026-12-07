import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.Contracts.CallSetup.WrapperTransfers
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.Contracts.Wire.AttestCompleted

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser
open Proof.CallSetup

/-- The observed decision uses this saved CPU context on a syscall reply or a resume of a blocked task. -/
inductive UsesWriteEntry (e : Edge) (entry : SyscallEntry) : Prop where
  | reply {answers} (selected : e.before.external.current = some pid1)
      (d : e.decision = .reply answers) (call : KernelData.PendingSyscall e.before.external pid1)
      (pending : e.before.external.pendingSyscall? pid1 = some call) (same : call.entry = entry)
  | resume {answers reason} (d : e.decision = .resume pid1 answers) (t : Task)
      (lookup : e.before.external.task? pid1 = some t) (blocked : t.phase = .blocked entry reason)

end ProvableZdr.Gate.Contracts.Reply
