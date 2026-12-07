import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.TruncateReply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.MappingGrowth

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.PendingSpaces
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.KernelStop Fields.File7

theorem keeps_of_unmapped {k : KernelData} {file} (safe : VM.NoFileMappings k file) :
    VM.TruncateKeepsSpaces k file := by
  apply (VM.truncateKeepsSpaces_iff k file).2
  unfold KernelData.truncateFileContents
  split
  · rfl
  · split
    rename_i backing contents _
    let next := { k with backing := backing, fileSystem := k.fileSystem.setContents file contents }
    change (next.syncFile file).spaces = k.spaces
    rw [VM.syncFile_of_unmapped next file (show VM.NoFileMappings next file from safe)]

end ProvableZdr.Gate.Proof.Sub.MTruncate.PendingSpaces
