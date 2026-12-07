import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyFilesPaired
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedFilesProducer
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.RecordedSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.EngineUserReady
import ProvableZdr.Gate.Proof.EngineSafety

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises

/-- A paired reply keeps the descriptor relation between the joint engine and its standalone
run: `read`, `open`, `close` and `readv` of descriptor 0 act alike on both machines, and every
other call keeps the rows the relation reads. -/
theorem replyFiles : Src.ReplyFilesSrc :=
  Src.replyFilesOfPaired Engine.prefixConfined recordedSite
    (Src.replyFilesPairedOf Engine.prefixConfined recordedSite engineUserReady
      (Src.soloSiteRepliesOf Src.soloRawFileFrames))

/-- The accepted exec establishes the descriptor relation between the joint engine and its
standalone run: the child's table has no reserved slot, and its input pipe holds one chunk. -/
theorem seedFiles : Src.SeedFilesSrc :=
  Src.seedFilesSrc

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
