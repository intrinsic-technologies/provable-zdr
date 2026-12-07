import ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeClose
import ProvableZdr.Gate.Proof.ProcFrames

namespace ProvableZdr.Gate.Proof.Cleanup.C2
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open ProvableZdr.Gate.Proof.Pid1Prov Launch

/- The close frame is restricted to child rows.  PID 1's task row is changed by
the return-to-user transition, while the successful close has no event output. -/
def InputCloseFrame (e : Edge) : Prop :=
  e.events = [] ∧
    (∀ tid : Tid, 1 < tid.val → e.after.external.task? tid = e.before.external.task? tid) ∧
    (∀ tid : Tid, 1 < tid.val →
      e.after.external.process? tid.toProcessId = e.before.external.process? tid.toProcessId)

end ProvableZdr.Gate.Proof.Cleanup.C2
