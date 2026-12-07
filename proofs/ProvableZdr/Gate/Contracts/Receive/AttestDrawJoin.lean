import ProvableZdr.Gate.Contracts.Receive.AttestShapes
import ProvableZdr.Gate.Contracts.CallSetup.WrapperIssueRoutes

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess CallSetup

/-- The recorded edge first installs the getrandom entry which returns to the wrapper RET. -/
def InstallsDrawEntry (e : Edge) : Prop :=
  ∃ entry : SyscallEntry, Engine.syscallNumber entry.context = 318 ∧ entry.returnPoint.rip = 0x400157 ∧
    (¬ ∃ task, e.before.external.task? pid1 = some task ∧ task.phase = .syscall entry) ∧
    ∃ task, e.after.external.task? pid1 = some task ∧ task.phase = .syscall entry

end ProvableZdr.Gate.Proof.Receive
