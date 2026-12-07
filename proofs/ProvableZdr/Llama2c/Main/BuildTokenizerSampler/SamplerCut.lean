import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerPre
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerEntry

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng

/-- R's actual allocation account discharges the final quantitative clause of
the native precondition, for the same H that occurs in this physical cut. -/
theorem nativePreAtSampler {l ds H} (roomR : HeapRoom accounts l)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (cut : CutState l .sampler ds H)
    (here : At l .sampler (atPrefix l ds)) :
    let s := atPrefix l ds
    let hc := heapCallAt l H s
    (mallocSpec (HeapReply (some l.tid))).pre hc hc.call.args s.external := by
  obtain ⟨token,_⟩ := (show SamplerSlot l H (atPrefix l ds) from cut.extra.1)
  exact nativePreWithLocals roomR ex cut.heap here token.toMainLocals

/-- The physical call, heap and VM thread selected from the incoming composition cut.
The allocation's precondition and re-entry use the same captured registers. -/
theorem samplerActivation {l s} (roomR : HeapRoom accounts l)
    (here : Here Concrete.carry l .sampler s) :
    ∃ ds H, atPrefix l ds = s ∧ CutState l .sampler ds H ∧
      let hc := heapCallAt l H s
      (mallocSpec (HeapReply (some l.tid))).pre hc hc.call.args s.external ∧
      ∃ t, Thread.enterFn Img.image "malloc" hc.call.args s.external samplerStack = some t ∧
        Agrees Img.instrs.lifting (launchThread Img.image s l.tid (some t)) ∧
        Running (launchThread Img.image s l.tid (some t)) l.tid t ∧ OnlyTask s l.tid := by
  obtain ⟨ds,H,ex,rfl,cut⟩ := here.2.1
  exact ⟨ds,H,rfl,cut,nativePreAtSampler roomR ex cut here.1,reenterSampler here⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
