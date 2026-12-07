import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Vsnprintf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Vsnprintf

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vsnprintf
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.vsnprintf.ir place_vsnprintf).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.vsnprintf.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.vsnprintf.ir place_vsnprintf) b := by
  have inside : b < 6 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.vsnprintf.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.vsnprintf.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 6, (4,4) ∈ entryMap (Fn.vsnprintf.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `vsnprintf` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "vsnprintf" := by
  chat_register_symbol_ext "vsnprintf" Fn.vsnprintf.fn place_vsnprintf Fn.vsnprintf.instrs_from0 Fn.vsnprintf.blocks_past Fn.vsnprintf.instrs_b0
    Tables.Vsnprintf.checked, Locality.Vsnprintf.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vsnprintf
