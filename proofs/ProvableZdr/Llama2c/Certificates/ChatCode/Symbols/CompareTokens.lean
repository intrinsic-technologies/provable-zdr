import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.CompareTokens
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.CompareTokens

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.CompareTokens
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.compare_tokens.ir place_compare_tokens).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.compare_tokens.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.compare_tokens.ir place_compare_tokens) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.compare_tokens.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.compare_tokens.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.compare_tokens.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `compare_tokens` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "compare_tokens" := by
  chat_register_symbol "compare_tokens" Fn.compare_tokens.fn place_compare_tokens Fn.compare_tokens.instrs_from0 Fn.compare_tokens.blocks_past Fn.compare_tokens.instrs_b0
    Tables.CompareTokens.checked, Locality.CompareTokens.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.CompareTokens
