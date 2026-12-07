import ProvableZdr.Llama2c.Parts.ChatLoop.PromptSlice

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

/-- Cover the repeated user guide, read, trim and render up to encode. -/
theorem againSlice {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (pureLocal : ChatPureLocal)
    (encode : ChatEncodeConcreteFacts l ds) :
    StageSlice l ds H .again :=
  ChatLoop.promptSlice true cut here pureLocal encode

end ProvableZdr.Llama2c.Parts.Chat
