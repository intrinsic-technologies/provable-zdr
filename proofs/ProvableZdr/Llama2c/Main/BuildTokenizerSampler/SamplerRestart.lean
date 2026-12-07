import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerBody
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open ScratchDepth.Interior

/-- The first return has the native post for its exact replies. Every accepted
timer expiry restarts the same invocation on the expired machine at the same rank. -/
theorem samplerRankedReturn {l ds H start t}
    (boundary : Here carry l .sampler (atPrefix l ds)) (cut : CutState l .sampler ds H)
    (state : atPrefix l ds=start.machine)
    (entered : Thread.enterFn Img.image "malloc" (samplerMappedCall l H start.machine).call.args
      start.machine.external samplerStack=some t)
    (agree : Agrees Img.instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid) :
    RankedReturn l ds start samplerStack (mallocSpec (HeapReply (some l.tid)))
      (samplerMappedCall l H start.machine) := by
  have slot : SamplerSlot l H (atPrefix l ds) := cut.extra.1
  have pre := samplerMappedPre slot (samplerPreFromSite (samplerEntryFacts ⟨boundary,H,cut⟩) cut boundary.1)
  obtain ⟨_,_,stage,_,_⟩ := cut.kernel.staged
  exact malloc_rankedReturn (HeapReply (some l.tid)) l ds start samplerStack _ _ t
    (state ▸ pre) entered agree run only (state ▸ (samplerStackLimits slot).1)
    (state ▸ cut.kernel.socketAbsent) (state ▸ stage.zombies)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
