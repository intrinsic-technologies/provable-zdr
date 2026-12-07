import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadvFileReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadvStdin
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ModelFileAgree

/-! # The regular-file sites of the engine's `readv`

`readvFileReply` replays a `readv` of the model or the tokenizer from two regular-file vector
read sites (`ReadvFileInputs`). They are built here from the pieces each depends on:

- the descriptor readers both runs resolve (`readvReaders`);
- the shared file fact `ModelFilesAgreeAt`: the file is a regular tmpfs file holding the same
  bytes in both runs;
- the transfer range of the open description, whose offset both runs share. An invalid range
  returns `EINVAL` alike and unchanged on both runs (`rangeInvalidPair`);
- the memory of the destination (`VectorMemory`): it maps no page of the file it reads, and
  each window it copies to is accessible.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- The regular-file vector read site of a descriptor reader over a known regular file. -/
def vectorSiteOf {k : KernelData} {raw : RawArguments} (reader : VectorReadDescriptor k raw)
    (metadata : FileMetadata) (present : k.fileSystem.metadata.get? reader.file = some metadata)
    (regular : metadata.kind = .regular) (size : Nat) (pages : Std.TreeMap Nat BackingStore.PageId compare)
    (contents : k.fileSystem.contents.get? reader.file = some (.known size pages))
    (iovecs : ImportedIovecs) (range : TransferRangeValid reader.desc.openFile.offset iovecs.request) :
    VectorReadSite k where
  table := reader.table
  file :=
    { toFileContext :=
        { toDescriptorContext := reader.desc, file := reader.file, metadata := metadata,
          targetIsFile := reader.target, metadataPresent := present }
      space := reader.space
      iovecs := iovecs
      readable := reader.read
      rangeValid := range }
  regular := ⟨size,pages,regular,contents,_,rfl⟩
  selected := reader.selectedSpace

/-- The two readers of one `readv` share the offset of their open description. -/
theorem readerOffsets {run j s jt st e raw} (site : ChildSyscallSite run j s jt st e)
    (jl : VectorReadDescriptor j.external raw) (sl : VectorReadDescriptor s.external raw) :
    jl.desc.openFile.offset = sl.desc.openFile.offset := by
  have tabAt {k : KernelState} {t tab} (p : StartupCall.Pending k run.tid t e)
      (atTab : k.external.currentFileTable? = some tab) : k.external.fileTable? t.fileTable = some tab := by
    simpa only [KernelData.currentFileTable?,KernelData.currentTask?,p.current,p.found,Option.bind_some] using atTab
  have leftSlot : jl.table.descriptors[jl.desc.descriptor]? = some jl.desc.entry := jl.desc.descriptorPresent
  have rightSlot : sl.table.descriptors[jl.desc.descriptor]? = some sl.desc.entry := by
    rw [jl.number,← sl.number]; exact sl.desc.descriptorPresent
  exact (site.files.agree site.joint.found site.solo.found (tabAt site.joint jl.selectedTable)
    (tabAt site.solo sl.selectedTable) leftSlot rightSlot jl.desc.openFilePresent sl.desc.openFilePresent).1

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
