import ProvableZdr.Gate.LinuxLemmas.Read
import LinuxUserProofs.Process.RegularReadChoice

/-! Match a regular-file copy and its offset update in two independently allocated kernels. -/

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

/-- Exact kernel state after the transfer. Every field outside the destination
backing and the selected open-file description comes from this machine's own kernel. -/
def ReadChoiceView.after {k table} (file : Read.FileTarget.Context k table) (backing : BackingStore) :
    ReadChoiceView → KernelData
  | .failed _ => k
  | .transferred count => ({k with backing}).setOpenFileOffset file.entry.openFileId file.openFile
      (file.openFile.offset + count)
  | .stopped count => if count = 0 then {k with backing} else
      ({k with backing}).setOpenFileOffset file.entry.openFileId file.openFile (file.openFile.offset + count)

end LinuxUserProofs.EngineProjection
