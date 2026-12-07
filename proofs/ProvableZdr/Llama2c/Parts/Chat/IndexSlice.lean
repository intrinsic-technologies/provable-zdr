import ProvableZdr.Llama2c.Parts.Encode.HeapStages

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

/-- Admit the selected sorted-table heap, then hand off the installed table or null fault. -/
theorem indexSlice {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (pureLocal : ChatPureLocal)
    (alloc : AllocSlice l ds H)
    (encode : ChatEncodeConcreteFacts l ds)
    (expiry : FaultExpiry l) :
    StageSlice l ds H .index := by
  obtain ⟨dispatch, invoke, travel, fault⟩ := Encode.encodeHeapStages cut here pureLocal alloc encode expiry
  intro p x source
  exact NativeEncode.indexStage dispatch invoke
    (NativeEncode.runIndex travel Encode.encodeIndexRoute Encode.installedTimers) fault source

end ProvableZdr.Llama2c.Parts.Chat
