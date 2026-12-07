import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.CheckpointImage

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs

/-- Replay mmap at a recorded engine reply. The pending child, its launch and the gate's
archived edges establish the backing image for either inode that fd 3 can name. -/
theorem mmapHandler {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf) (ready : Sub.GenModel.EngineUserReady) :
    ReplyHandlerSrc run loaded Llama2c.SYS_mmap :=
  mmapHandler_of_image launch safe ready (checkpointFdImageOfSource safe)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
