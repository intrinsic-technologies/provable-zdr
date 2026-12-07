import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloFramesIO

/-! # The raw file frames

`soloRawFileFrames_of` (`SoloFrames.lean`) dispatches on the allowed numbers; read, write, readv
and writev come from `soloIOFileFrames` (`SoloFramesIO.lean`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

theorem soloRawFileFrames : SoloRawFileFrames :=
  soloRawFileFrames_of soloIOFileFrames

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
