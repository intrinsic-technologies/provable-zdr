import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerBody
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Allocators

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Concrete CallLegs
open Mallocng.ScratchDepth.Interior

/-- Each user instruction of the actual sampler malloc, including its first
matching return, has the observation given by the allocator certificate. -/
theorem samplerObserved {l ds H start t}
    (here : Here carry l .sampler (atPrefix l ds)) (cut : CutState l .sampler ds H)
    (state : atPrefix l ds=start.machine)
    (entered : Thread.enterFn Img.image "malloc" (samplerMappedCall l H start.machine).call.args
      start.machine.external samplerStack=some t)
    (ag : Agrees Img.instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid) :
    Observe.Facts l ds start samplerStack :=
  samplerAdmitted here cut state entered ag run only (malloc_observedInteriorFacts _)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
