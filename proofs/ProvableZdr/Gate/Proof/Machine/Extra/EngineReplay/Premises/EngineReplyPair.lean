import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.HandlersWired
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.EngineUserReady
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.EngineReplyFiles
import ProvableZdr.Gate.Proof.EngineSafety

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises

/-- Pair the accepted engine reply with the corresponding standalone reply: the handler table
at the recorded site, with the descriptor relation across the reply. -/
theorem engineReplyPair : Src.EngineReplyPairSrc :=
  Src.engineReplyPairWired Engine.prefixConfined engineUserReady replyFiles

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
