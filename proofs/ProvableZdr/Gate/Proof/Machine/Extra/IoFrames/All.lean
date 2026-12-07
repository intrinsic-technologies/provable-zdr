import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.OpenReply
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadReply
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadFileSystem
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadvReply
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.WriteReply
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.WritevCase
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.WritevReply

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames

theorem replyFrames : IoReplyFrames :=
  replyFrames_iff.mpr ⟨readReply,writeReply,openReply,readvReply,writevReply⟩

theorem fileSystem : IoFileSystem :=
  fileSystem_iff.mpr ⟨readFileSystem,writeFileSystem_of_marker Sub.Pid1FdSources.markerWriteExcluded,
    openFileSystem,readvFileSystem,writevFileSystem⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
