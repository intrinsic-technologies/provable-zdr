import ProvableZdr.Llama2c.Parts.Checkpoint.FopenObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.FreadObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.FseekObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.FtellObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.OpenObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.MmapObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.AtFopen
import ProvableZdr.Llama2c.Parts.Checkpoint.OfKeptBytes
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopen
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenNull
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFread
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFseek
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFtell
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFclose
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterOpen
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterOpenFail
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterMmap
import ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut
import ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile
import ProvableZdr.Llama2c.Parts.Checkpoint.AtFopenExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.OfKeptBytesExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenNullExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFreadExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFseekExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFtellExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFcloseExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AtFopenSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.OfKeptBytesSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFreadSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFseekSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFtellSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFcloseSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterOpenSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterMmapSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenPathApart
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc
import ProvableZdr.Llama2c.Parts.Checkpoint.FopenNoLockfile
import ProvableZdr.Llama2c.Parts.Checkpoint.OfKeptBytesGlobal
import ProvableZdr.Llama2c.Parts.Checkpoint.PrologueSites
import ProvableZdr.Llama2c.Parts.Checkpoint.FopenSites
import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites
import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseSites
import ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites
import ProvableZdr.Llama2c.Parts.Checkpoint.MmapSites
import ProvableZdr.Llama2c.Parts.Checkpoint.ShortExitSites
import ProvableZdr.Llama2c.Parts.Checkpoint.FopenExitSites
import ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Composition.CallLegs
open Llama2c.ReadCheckpoint.CheckpointSiteStages

/-- Unconditional coverage from each exhausted checkpoint boundary through Concrete.weights. -/
theorem checkpointSites :
  ∀ l ds, SiteBoundary l .checkpoint ds →
      (Ladder.trace P l.initial ds).ending = .exhausted → SitesFrom l .weights ds := by
  let rules : LocalRules := {
    checkpointFopenObligations := @checkpointFopenObligations
    checkpointFcloseObligations := @checkpointFcloseObligations
    checkpointFreadObligations := @checkpointFreadObligations
    checkpointFseekObligations := @checkpointFseekObligations
    checkpointFtellObligations := @checkpointFtellObligations
    checkpointOpenObligations := @checkpointOpenObligations
    checkpointMmapObligations := @checkpointMmapObligations
    atFopen := @atFopen
    ofKeptBytes := @ofKeptBytes
    afterFopen := @afterFopen
    afterFopenNull := @afterFopenNull
    afterFread := @afterFread
    afterFseek := @afterFseek
    afterFtell := @afterFtell
    afterFclose := @afterFclose
    afterOpen := @afterOpen
    afterOpenFail := @afterOpenFail
    afterMmap := @afterMmap
    checkpointMapperCut := @checkpointMapperCut
    checkpointNoLockfile := @checkpointNoLockfile
    checkpointFopenNoLockfile := @checkpointFopenNoLockfile
    atFopenExtra := @atFopenExtra
    ofKeptBytesExtra := @ofKeptBytesExtra
    afterFopenExtra := @afterFopenExtra
    afterFopenNullExtra := @afterFopenNullExtra
    afterFreadExtra := @afterFreadExtra
    afterFseekExtra := @afterFseekExtra
    afterFtellExtra := @afterFtellExtra
    afterFcloseExtra := @afterFcloseExtra
    afterFopenPathApart := @afterFopenPathApart
    afterFopenMalloc := @afterFopenMalloc
    ofKeptBytesGlobal := @ofKeptBytesGlobal
    atFopenSentinels := @atFopenSentinels
    ofKeptBytesSentinels := @ofKeptBytesSentinels
    afterFopenSentinels := @afterFopenSentinels
    afterFreadSentinels := @afterFreadSentinels
    afterFseekSentinels := @afterFseekSentinels
    afterFtellSentinels := @afterFtellSentinels
    afterFcloseSentinels := @afterFcloseSentinels
    afterOpenSentinels := @afterOpenSentinels
    afterMmapSentinels := @afterMmapSentinels
  }
  have endWeights : Covered weights := fun _ _ cut _ => SitesFrom.boundary cut
  have mmapFail : Covered (diagnostic 27) := fun l ds h => checkpointRawExitSites l ds (.inl h)
  have openFail : Covered (diagnostic 29) := fun l ds h => checkpointRawExitSites l ds (.inr h)
  have mapped := (checkpointMmapSites rules).thenSites (endWeights.either mmapFail)
  have reopened := (checkpointReopenSites rules).thenSites (mapped.either openFail)
  have afterTell := (checkpointCloseSites rules).thenSites reopened
  have classifier := (checkpointTellSites rules).thenSites (afterTell.either checkpointShortExitSites)
  have magic := (checkpointConfigSites rules).thenSites (classifier.either checkpointShortExitSites)
  have atOpen := (checkpointFopenSites rules).thenSites (magic.either checkpointFopenExitSites)
  exact (checkpointPrologueSites rules).thenSites atOpen

end ProvableZdr.Llama2c.Parts.Checkpoint
