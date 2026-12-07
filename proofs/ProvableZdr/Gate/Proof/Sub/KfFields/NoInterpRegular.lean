import ProvableZdr.Gate.Proof.Sub.KfFields.FileIORegular
import ProvableZdr.Gate.Proof.Sub.KfFields.NoInterpMemory
import ProvableZdr.Gate.Proof.Sub.KfFields.NoInterpResume

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Interp.ValidRegular
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame Fields.File7
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk ValidRetry
variable {k : KernelData} {table : FileTable}


instance : FileIO.RegularEdits NoInterp where
  tables old tasks spaces _ _ := by
    simpa only [NoInterp, KernelData.space?, KernelData.task?, spaces, tasks] using old
  sync file old := valid_syncFile old file

end ProvableZdr.Gate.Proof.Sub.KfFields.Interp.ValidRegular
