import ProvableZdr.Gate.Proof.Sub.KfFields.FileIORegular
import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedMemory
import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedResume

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Spaces.OwnedRegular
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame Fields.File7
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk OwnerRetry
variable {k : KernelData} {table : FileTable}

instance : FileIO.RegularEdits SpacesOwned where
  tables old tasks spaces _ _ := by
    simpa only [SpacesOwned, KernelData.space?, KernelData.task?, spaces, tasks] using old
  sync file old := owned_syncFile old file

end ProvableZdr.Gate.Proof.Sub.KfFields.Spaces.OwnedRegular
