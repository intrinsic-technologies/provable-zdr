import ProvableZdr.Llama2c.Main.Cleanup.FreeLog
import ProvableZdr.Llama2c.Main.Cleanup.SamplerReceipt

namespace ProvableZdr.Llama2c.Main.Cleanup
open LinuxUser LinuxUserProofs Composition Composition.Concrete

abbrev SamplerEntryAt l := FreeEntryAt l Cut.samplerFreed.pc
abbrev SamplerLog l := FreeLog l Cut.samplerFreed.pc

theorem samplerEntryAt {l ds} (h : At l .freeSampler (atPrefix l ds)) : SamplerEntryAt l ds ds :=
  ⟨h.1,rfl,h.2.1⟩

end ProvableZdr.Llama2c.Main.Cleanup
