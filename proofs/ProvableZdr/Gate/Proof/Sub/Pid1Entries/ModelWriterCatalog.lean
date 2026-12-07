import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriterReplies
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Umask

namespace ProvableZdr.Gate.Proof.Pid1Entries
open FsContexts

/-- The pending catalog calls preserve PID 1's boot umask at model-file creation. -/
theorem modelWriterReplies_of_catalog (catalog : RawRows DefaultMask catalogRows) :
    ModelWriterReplies :=
  modelWriterReplies_of_umask (pid1Umask_of_catalog catalog)

end ProvableZdr.Gate.Proof.Pid1Entries
