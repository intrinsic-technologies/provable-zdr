import ProvableZdr.Gate.Proof.Sub.KfFields.PendingCurrent
import ProvableZdr.Gate.Proof.Machine.Invariant

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser

/-- A PID-1 task in syscall entry phase owns the current CPU. -/
theorem pid1PendingCurrent {h s w} {task : Task} {entry : SyscallEntry}
    (inv : Invariant installed h s w) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) : s.external.current = some pid1 :=
  PendingCurrent.of_prefix inv inv.prefixMachineInv found phase

end ProvableZdr.Gate.Proof.Sub.KfFields
