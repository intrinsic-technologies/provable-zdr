import ProvableZdr.Gate.Proof.Sub.KfFields.FileIORegular
import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwnedMemory
import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwnedResume

namespace ProvableZdr.Gate.Proof.Sub.KfFields.OwnedRegular
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame Fields.File7
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk OwnerRetry
variable {k : KernelData} {table : FileTable}

instance : FileIO.RegularEdits ModelMappingOwned where
  tables old tasks spaces _ _ := by
    simpa only [ModelMappingOwned, KernelData.space?, KernelData.task?, spaces, tasks] using old
  sync file old := owned_syncFile old file

end ProvableZdr.Gate.Proof.Sub.KfFields.OwnedRegular
