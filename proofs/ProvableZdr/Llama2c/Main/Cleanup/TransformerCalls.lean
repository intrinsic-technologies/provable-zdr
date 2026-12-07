import ProvableZdr.Llama2c.Main.Cleanup.TransformerReturnSite
import ProvableZdr.Llama2c.Main.Cleanup.InnerFree

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.RunState

/-- The actual lifted continuation of one weight, state, or classifier CALL. -/
noncomputable def ReleaseSite.innerReturn (site : ReleaseSite) (stack : Free.Frames) : InnerFreeReturn :=
  ⟨site.pc,site.frames stack,fun o => site.returned o stack,site.pops,fun ag run => site.registers ag run⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
