import ProvableZdr.Llama2c.Parts.ChatLoop.PromptSlice

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

/-- Cover one selected forward and its model output through the limit test. -/
theorem positionSlice {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (pureLocal : ChatPureLocal)
    (model : ChatPositionModelAtPos l (atPrefix l ds)) (fault : FaultInputAtPos l (atPrefix l ds))
    (expiry : FaultExpiry l) :
    StageSlice l ds H .position :=
  ChatLoop.positionWithOutput cut pureLocal model fault expiry

end ProvableZdr.Llama2c.Parts.Chat
