import ProvableZdr.Llama2c.Parts.ChatNativeRules
import ProvableZdr.Llama2c.ChatLoop.FaultExpiry

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

/-- Transport all five represented store faults through an accepted timer expiry. -/
theorem faultExpiry (l : Launch) : FaultExpiry l := @chatFaultExpired l

end ProvableZdr.Llama2c.Parts.Chat
