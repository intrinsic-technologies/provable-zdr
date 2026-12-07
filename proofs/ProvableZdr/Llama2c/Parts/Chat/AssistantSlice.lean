import ProvableZdr.Llama2c.Parts.ChatLoop.PromptSlice

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

/-- Cover the assistant guide and count selection up to forward. -/
theorem assistantSlice {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (pureLocal : ChatPureLocal) :
    StageSlice l ds H .assistant :=
  ChatLoop.assistantWithPrintf cut pureLocal

end ProvableZdr.Llama2c.Parts.Chat
