import ProvableZdr.Llama2c.Musl.Stdio.WriterFrame
import ProvableZdr.Llama2c.Musl.Stdio.StdoutCall

namespace ProvableZdr.Llama2c.Musl.Stdio.WriterCase
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev directed (first : Bool) := withDirection (uniform first) (caller first)

theorem directedBudget (first : Bool) : ∀ N, CallsBudgetAt image (name first) (directed first) N (if first then 95 else 71) := by
  cases first
  · intro N a v m sz hp s
    exact WriteRequest.directionBudget N a v m sz ⟨hp.1.1,hp.1.2,hp.2⟩ s
  · exact StdoutWrite.directionBudget

end ProvableZdr.Llama2c.Musl.Stdio.WriterCase
