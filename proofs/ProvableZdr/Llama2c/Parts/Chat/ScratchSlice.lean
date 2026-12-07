import ProvableZdr.Llama2c.Parts.Encode.HeapStages

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

/-- Admit one paid scratch visit and release that allocation on return to the assistant. -/
theorem scratchSlice {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (pureLocal : ChatPureLocal)
    (alloc : AllocSlice l ds H)
    (encode : ChatEncodeConcreteFacts l ds)
    (expiry : FaultExpiry l) :
    StageSlice l ds H .scratch := by
  obtain ⟨dispatch, invoke, travel, fault⟩ := Encode.encodeHeapStages cut here pureLocal alloc encode expiry
  intro p x source
  exact NativeEncode.scratchStage dispatch invoke
    (NativeEncode.runScratch travel Encode.encodeScratchRoute Encode.releaseTimers)
    (Encode.dispatchScratchFree cut Encode.encodeCode travel Encode.releaseTimers) (Encode.finishScratchFree cut invoke) fault source

end ProvableZdr.Llama2c.Parts.Chat
