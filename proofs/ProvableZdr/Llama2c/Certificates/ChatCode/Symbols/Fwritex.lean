import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Fwritex
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Fwritex

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Fwritex
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__fwritex.ir place___fwritex).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__fwritex.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__fwritex.ir place___fwritex) b := by
  have inside : b < 18 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__fwritex.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__fwritex.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 18, (4,4) ∈ entryMap (Fn.__fwritex.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__fwritex` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__fwritex" := by
  chat_register_symbol "__fwritex" Fn.__fwritex.fn place___fwritex Fn.__fwritex.instrs_from0 Fn.__fwritex.blocks_past Fn.__fwritex.instrs_b0
    Tables.Fwritex.checked, Locality.Fwritex.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Fwritex
