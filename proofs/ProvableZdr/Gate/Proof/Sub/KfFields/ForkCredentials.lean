import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialHistory
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
open Spec Spec.Gate LinuxUser

/-- PID 1 supplies the boot credentials at the fork of the gate child. -/
theorem at_fork {h s w} (call : KernelData.PendingSyscall s.external pid1)
    (inv : Invariant installed h s w) (_mi : MachineInv s)
    (_fork : Engine.syscallNumber call.entry.context = 57) : call.task.credentials = Credentials.initCred :=
  of_prefix inv inv.prefixMachineInv call

end ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
