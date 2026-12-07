import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Chat
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Chat

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Chat
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.chat.ir place_chat).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.chat.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.chat.ir place_chat) b := by
  have inside : b < 114 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.chat.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.chat.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 114, (4,4) ∈ entryMap (Fn.chat.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `chat` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "chat" := by
  chat_register_symbol_ext "chat" Fn.chat.fn place_chat Fn.chat.instrs_from0 Fn.chat.blocks_past Fn.chat.instrs_b0
    Tables.Chat.checked, Locality.Chat.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Chat
