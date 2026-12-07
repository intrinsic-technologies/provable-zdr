import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtWeights
import ProvableZdr.Gate.Proof.WriteHistory
import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedSrc
import ProvableZdr.Gate.Proof.WriteHistorySrc

/-! # Two inputs of the record point's model file, from the source facts

`CreateSpacesAllocatedSrc` and `PendingWriteHistorySrc` (`Src/FileAtInputs.lean`), below
`Machine/HistoryInduction`: the page bound of the reply's target from its source facts
(`spaces_pages_below_of_source`) and the pending write's history from the write's source facts
(`pending_write_history_src`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser

theorem createSpacesAllocatedSrc : CreateSpacesAllocatedSrc :=
  fun _ next srcU _ _ _ _ _ _ _ _ => Sub.KfFields.Spaces.spaces_pages_below_of_source next srcU

theorem pendingWriteHistorySrc : PendingWriteHistorySrc :=
  fun inv src p step call pid nr => pending_write_history_src inv src p step call pid nr

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt
