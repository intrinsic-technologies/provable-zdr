import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.OtherWriters
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.EffectFiles
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelFileHistory

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly

/-- A private engine mmap reads a whole inode 7 at every reached source. This
discharges the final premise of the four non-model-writer replies. -/
theorem otherWriterReplies : Quiet.Handlers.OtherWriterReplies :=
  Quiet.Handlers.otherWriterReplies_of @Pid1Entries.modelFileWhole_holds

/-- Add PID 1's model-file writes and modifying opens to the four catalog rows. -/
theorem fileRowReplies_of_modelWriter (model : Pid1Entries.ModelWriterReplies) : FileRowReplies :=
  Quiet.Handlers.fileRowReplies_of model otherWriterReplies

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
