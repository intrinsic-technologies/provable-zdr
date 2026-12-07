import ProvableZdr.Llama2c.MapWeights.Live
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocals

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs Musl.Stdio Llama2c.Main.BuildTokenizerSampler

/-- Caller data surviving the mapper. The spills below main's base already
    live in the mandatory 104-byte prefix of `keep`. The two prompt sentinels
    have their own tight malloc frame. -/
def endpointRanges (p : Plan) : List Range :=
  let base := p.outer.rsp+120
  [(p.outer.rsp+104,16), (0x413000,0x2de8), (0x416fd8,8), (p.map,7160352768),
   (base+8,8), (base+16,8), (base+24,8), (base+32,8),
   (Llama2c.Main.Mode.Test.generate.literal,9), (Llama2c.Main.Mode.Test.chat.literal,5),
   (memLoad p.outer.mem (base+8) 64,5), (memLoad p.outer.mem (base+16) 64,8), (base+920,56)] ++
    FileHeap.staticRanges

def Plan.withEndpointRanges (p : Plan) : Plan := { p with keep := endpointRanges p }

theorem Plan.endpointKeep {p : Plan} {k : Range} (member : k ∈ endpointRanges p) :
    k ∈ MapWeights.keep p.withEndpointRanges := List.mem_append_right _ member

/-- The six main callee-save slots and the return word are contiguous. -/
theorem Plan.mainSavesKeep (p : Plan) :
    (p.outer.rsp+120+920,56) ∈ MapWeights.keep p.withEndpointRanges := by
  apply p.endpointKeep
  simp [endpointRanges]

theorem Plan.endpointMallocKeep {p : Plan} {k : Range} (member : k ∈ endpointRanges p) :
    k ∈ callKeep p.withEndpointRanges := List.mem_append_left _ (p.endpointKeep member)

theorem Plan.staticKeep (p : Plan) {k : Range} (member : k ∈ FileHeap.staticRanges) :
    k ∈ MapWeights.keep p.withEndpointRanges := p.endpointKeep (List.mem_append_right _ member)

theorem Plan.imageKeep (p : Plan) :
    ((0x413000,0x2de8) : Range) ∈ MapWeights.keep p.withEndpointRanges ∧
    ((0x416fd8,8) : Range) ∈ MapWeights.keep p.withEndpointRanges :=
  ⟨p.endpointKeep (by simp [endpointRanges]),p.endpointKeep (by simp [endpointRanges])⟩

theorem Plan.stackKeep (p : Plan) :
    (p.outer.rsp,104) ∈ callKeep p.withEndpointRanges ∧
    (p.outer.rsp+104,16) ∈ callKeep p.withEndpointRanges :=
  ⟨List.mem_append_left _ (by simp [MapWeights.keep,Plan.withEndpointRanges]),
    p.endpointMallocKeep (by simp [endpointRanges])⟩

end ProvableZdr.Llama2c.MapWeights
