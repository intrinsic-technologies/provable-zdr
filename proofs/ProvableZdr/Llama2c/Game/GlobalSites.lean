import ProvableZdr.Llama2c.MapWeights.WeightsField
import ProvableZdr.Llama2c.Game.SiteIntervals
import ProvableZdr.Llama2c.Main.StartupLegs.Facts
import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerLeg
import ProvableZdr.Llama2c.Main.BuildTransformer.CheckpointLeg
import ProvableZdr.Llama2c.Main.BuildTransformer.StateLeg
import ProvableZdr.Llama2c.RunState.Machine.RunState
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerLeg
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Row
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerLeg
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerMalloc
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ModeLeg
import ProvableZdr.Llama2c.Main.Cleanup.DestructorEnter
import ProvableZdr.Llama2c.Main.Cleanup.SamplerFree
import ProvableZdr.Llama2c.Main.Cleanup.TransformerFree
import ProvableZdr.Llama2c.Main.Cleanup.MainReturn
import ProvableZdr.Llama2c.Main.Cleanup.ExitEnter
import ProvableZdr.Llama2c.Main.Exit.Finish

import ProvableZdr.Llama2c.Main.StartupLegs.Argv
import ProvableZdr.Llama2c.Main.StartupLegs.Crt

namespace ProvableZdr.Llama2c.Composition

/-- The remaining row companions, in execution order. Each covers decision prefixes
    from its entry cut, including prefixes that end before a normal return. -/
structure PendingSiteIntervals : Prop where
  checkpointRead : ∀ l, SiteInterval l .checkpoint (some .weights)
  weights : ∀ l, SiteInterval l .weights (some .weightsBack) := ProvableZdr.Llama2c.MapWeights.weightsSites
  tokenizer : ∀ l, SiteInterval l .tokenizer (some .tokenizerBack)
  chat : ∀ l, SiteInterval l .chat (some .chatBack)

/-- Follow the same decision prefix through every handoff from ELF entry to exit. -/
theorem PendingSiteIntervals.chain (rows : PendingSiteIntervals) (l : Launch) :
    SiteChain l .elf siteCuts :=
  ⟨Startup.crtSites l, Startup.argvSites l, TransformerEnter.sites l, rows.checkpointRead l,
   rows.weights l, CheckpointReturn.sites l, StateEnter.sites l, ProvableZdr.Llama2c.RunState.Machine.sites l,
   ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Legs.tokenizerEnterSites l, rows.tokenizer l,
   ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Legs.samplerEnterSites l, ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Legs.samplerMallocSites l,
   ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Legs.modeSites l, rows.chat l,
   ProvableZdr.Llama2c.Main.Cleanup.Cleanup.samplerFreeEnterSites l, ProvableZdr.Llama2c.Main.Cleanup.samplerFreeSites l,
   ProvableZdr.Llama2c.Main.Cleanup.Cleanup.tokenizerFreeEnterSites l,
   ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.tokenizerFreeSites l,
   ProvableZdr.Llama2c.Main.Cleanup.Cleanup.transformerFreeEnterSites l, ProvableZdr.Llama2c.Main.Cleanup.transformerFreeSites l,
   ProvableZdr.Llama2c.Main.Cleanup.Epilogue.mainReturnSites l, ProvableZdr.Llama2c.Main.Cleanup.CRT.exitEnterSites l,
   ProvableZdr.Llama2c.Main.Exit.sites l⟩

/-- The remaining row intervals supply both global fields from the concrete launch. -/
theorem PendingSiteIntervals.siteFields (rows : PendingSiteIntervals) :
    (∀ l, HeapRoom Concrete.accounts l) ∧ (∀ l, ShutdownWords l) :=
  have sites (l : Launch) := siteObligations (Concrete.launchFacts l) (rows.chain l)
  ⟨fun l => (sites l).1, fun l => (sites l).2⟩

end ProvableZdr.Llama2c.Composition
