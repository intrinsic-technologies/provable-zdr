import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwnedRegular
import ProvableZdr.Gate.Proof.Sub.KfFields.FileIODispatch
import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwnedAdmin

namespace ProvableZdr.Gate.Proof.Sub.KfFields.OwnedIO
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Fields.File7 KernelFrame
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Walk OwnerRetry OwnedRegular
variable {k : KernelData} {table : FileTable}

theorem dispatch {s : KernelState} {tid answers r} (mi : MachineInv s) (old : ModelMappingOwned s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : ModelMappingOwned r.kernel :=
  FileIO.dispatch (F := ModelMappingOwned) mi old call member ran

end ProvableZdr.Gate.Proof.Sub.KfFields.OwnedIO
