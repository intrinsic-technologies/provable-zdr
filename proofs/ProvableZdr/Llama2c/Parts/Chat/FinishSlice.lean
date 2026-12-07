import ProvableZdr.Llama2c.Parts.ChatLoop.PromptSlice

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

/-- Cover the last putchar and tail free through the sealed main return. -/
theorem finishSlice {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (pureLocal : ChatPureLocal)
    (alloc : AllocSlice l ds H)
    (tail : TailPoint l ds H (ChatReachedPoint l ds H)) :
    StageSlice l ds H .finish :=
  ChatLoop.finishWithNewline cut here pureLocal alloc tail

end ProvableZdr.Llama2c.Parts.Chat
