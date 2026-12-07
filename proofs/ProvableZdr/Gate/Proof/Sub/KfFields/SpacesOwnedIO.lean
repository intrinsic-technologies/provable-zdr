import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedRegular
import ProvableZdr.Gate.Proof.Sub.KfFields.FileIODispatch
import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedAdmin

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Spaces.OwnedIO
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Fields.File7 KernelFrame
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Walk OwnerRetry OwnedRegular
variable {k : KernelData} {table : FileTable}

theorem dispatch {s : KernelState} {tid answers r} (mi : MachineInv s) (old : SpacesOwned s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : SpacesOwned r.kernel :=
  FileIO.dispatch (F := SpacesOwned) mi old call member ran

end ProvableZdr.Gate.Proof.Sub.KfFields.Spaces.OwnedIO
