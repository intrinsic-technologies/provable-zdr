import ProvableZdr.Llama2c.Main.Cleanup.SamplerWalk
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.FreeWrites

namespace ProvableZdr.Llama2c.Main.Cleanup
open Spec Composition Composition.Concrete Composition.CallLegs

/-- The sampler destructor tail-calls free on its owned buffer and returns to main. -/
theorem samplerFree (l : Launch) : NativeCallAt carry l .freeSampler :=
  (samplerFreeWithWrites (l:=l) BuildTokenizerSampler.WriteForms.freeWrites).1

/-- Site obligations over the physical decisions of that invocation, through its first RET. -/
theorem samplerFreeSites (l : Launch) : SiteInterval l .freeSampler (some .samplerFreed) :=
  (samplerFreeWithWrites (l:=l) BuildTokenizerSampler.WriteForms.freeWrites).2

end ProvableZdr.Llama2c.Main.Cleanup
