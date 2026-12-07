import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerCut
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapWrites

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs Spec Composition Concrete

/-- The eight-byte push into main's stack window gives the heap premise of
`localsAfterPush` on the store reached by the tokenizer CALL. -/
theorem heapAfterTokenizerPush {l H s base} {z : KernelState} (before : MainLocals l H s base)
    (fr : KeptBytes s.external z.external [(base-8,8)]) :
    Llama2c.Calls.HeapHere (heapEnv l) H 0x418078 (samplerKeep s.external base)
      z.external (base+968) 32712 56 := by
  apply before.heap.kept fr
  intro k hk
  obtain rfl := List.mem_singleton.mp hk
  exact ⟨976,by decide,by change 8≤976+56; decide,by change base-8=(base+968)-976; bv_normalize⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
