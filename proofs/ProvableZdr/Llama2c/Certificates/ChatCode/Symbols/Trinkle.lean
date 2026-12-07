import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Trinkle
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Trinkle

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Trinkle
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.trinkle.ir place_trinkle).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.trinkle.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.trinkle.ir place_trinkle) b := by
  have inside : b < 24 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.trinkle.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.trinkle.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 24, (4,4) ∈ entryMap (Fn.trinkle.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `trinkle` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "trinkle" := by
  chat_register_symbol_ext "trinkle" Fn.trinkle.fn place_trinkle Fn.trinkle.instrs_from0 Fn.trinkle.blocks_past Fn.trinkle.instrs_b0
    Tables.Trinkle.checked, Locality.Trinkle.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Trinkle
