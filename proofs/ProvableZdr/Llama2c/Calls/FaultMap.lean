import LinuxUserProofs.VM.CallContract
import ProvableZdr.Llama2c.Img.Instrs

namespace ProvableZdr.Llama2c.Calls
open X86Proofs.VM LinuxUser LinuxUserProofs.VM

/-- The represented execution of runq uses the register map certified for its image. -/
abbrev ImageFaultMap (S : CallsSpec true) : Prop :=
  S.faultMap = none ∨ S.faultMap = some Img.instrs.knows

abbrev ImageFaultEvidence (K : Knows) (img : Image KernelData) (tid : Tid) (u : Thread KernelData) :=
  Nonempty (StoreFaultThread K img tid u) ∨ Nonempty (StoreFaultThread Img.instrs.knows img tid u)

/-- Forward either kind of child certificate to a contract using the runq image map. -/
theorem imageFaultEvidence {S : CallsSpec true} {K img tid u}
    (map : ImageFaultMap S) (cert : S.StoreFaultEvidence K img tid u) : ImageFaultEvidence K img tid u := by
  unfold CallsSpec.StoreFaultEvidence at cert
  rcases map with current | represented
  · rw [current] at cert
    exact .inl cert
  · rwa [represented] at cert

end ProvableZdr.Llama2c.Calls
