import ProvableZdr.Gate.Proof.Sub.KfFields.FileIORegular
import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidMemory
import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidResume

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid.ValidRegular
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame Fields.File7
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk ValidRetry
variable {k : KernelData} {table : FileTable}

instance : FileIO.RegularEdits SpacesValid where
  tables old tasks spaces _ _ := by
    simpa only [SpacesValid, KernelData.space?, KernelData.task?, spaces, tasks] using old
  sync file old := valid_syncFile old file

end ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid.ValidRegular
