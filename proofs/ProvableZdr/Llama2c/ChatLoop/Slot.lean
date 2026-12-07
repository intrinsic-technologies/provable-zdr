import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Slots
import ProvableZdr.Llama2c.Main.Cleanup.Slots
import ProvableZdr.Llama2c.Pipe.Site

namespace ProvableZdr.Llama2c.ChatLoop
open X86Proofs LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Mallocng

/-- Main's RSP immediately before its CALL to chat. -/
def mainBase (s : KernelState) := reg s .rsp + 8

def systemPromptAddr (s : KernelState) := mainBase s - 2240
def userPromptAddr (s : KernelState) := mainBase s - 1728

/-- Resources at the physical chat entry. The common cut supplies the FILE
    representations and saved call arguments. Both tokenizer views describe
    the same tables, before the first call to encode installs its index. -/
structure ChatSlot (l : Launch) (H : HeapState) (s : KernelState) : Prop where
  locals : Main.BuildTokenizerSampler.MainLocalsMem l H s (mainBase s)
  transformer : Main.Cleanup.Transformer l H s (mainBase s)
  tokenizer : ∃ t, Main.Cleanup.Tokenizer H s (mainBase s) t 0 ∧
    Activation.Vocabulary s.external H (mainBase s + 368) t
  sampler : Main.BuildTokenizerSampler.SamplerFields s.external (mainBase s)
  probabilities : let base := mainBase s
    let p := memLoad s.external (base+56) 64
    (p = 0 ∨ (p,256000) ∈ H.allocs) ∧
      (p ≠ 0 → (∀ i < 26, p ≠ Main.Cleanup.transformerField s.external (base+80) i) ∧
        p ≠ memLoad s.external (base+368) 64)
  zero : (LinuxUserProofs.Memory.space s.external).mappingAt? 0 = none
  control : MxcsrDefault s
  compute : TransformerCompute H s.external (mainBase s)

theorem ChatSlot.promptEnds {l H s} (slot : ChatSlot l H s) :
    memLoad s.external (systemPromptAddr s + 511) 8 = 0 ∧
    memLoad s.external (userPromptAddr s + 511) 8 = 0 := by
  have system : systemPromptAddr s + 511 = mainBase s - 1729 := by unfold systemPromptAddr; bv_omega
  have user : userPromptAddr s + 511 = mainBase s - 1217 := by unfold userPromptAddr; bv_omega
  rw [system,user]
  exact slot.locals.sentinels

end ProvableZdr.Llama2c.ChatLoop
