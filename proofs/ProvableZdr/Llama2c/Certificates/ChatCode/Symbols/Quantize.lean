import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Quantize
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Quantize

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Quantize
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.quantize.ir place_quantize).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.quantize.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.quantize.ir place_quantize) b := by
  have inside : b < 15 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.quantize.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.quantize.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 15, (4,4) ∈ entryMap (Fn.quantize.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `quantize` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "quantize" := by
  chat_register_symbol "quantize" Fn.quantize.fn place_quantize Fn.quantize.instrs_from0 Fn.quantize.blocks_past Fn.quantize.instrs_b0
    Tables.Quantize.checked, Locality.Quantize.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Quantize
