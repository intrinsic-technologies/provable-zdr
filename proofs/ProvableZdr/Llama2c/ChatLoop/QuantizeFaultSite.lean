import ProvableZdr.Llama2c.Compute.Quantize.StoreForms

namespace ProvableZdr.Llama2c.ChatLoop
open X86Proofs.VM LinuxUser LinuxUserProofs.VM

/-- The scaled index is part of the fault address at both quantize stores.
    A timer restart reuses the represented registers with the new store. -/
def QuantizeFaultSite (u : Thread KernelData) : Prop :=
  ∃ site : Compute.Quantize.NullStore, Llama2c.BuildTokenizer.Encode.FaultAt site.pc 0 u ∧
    Llama2c.BuildTokenizer.Represented.WordAt u site.indexReg 0

end ProvableZdr.Llama2c.ChatLoop
