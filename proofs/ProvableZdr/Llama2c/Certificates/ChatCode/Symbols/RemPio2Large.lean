import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.RemPio2Large
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.RemPio2Large

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.RemPio2Large
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.__rem_pio2_large.ir place___rem_pio2_large).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__rem_pio2_large.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.__rem_pio2_large.ir place___rem_pio2_large) b := by
  have inside : b < 123 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__rem_pio2_large.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__rem_pio2_large.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 123, (4,4) ∈ entryMap (Fn.__rem_pio2_large.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__rem_pio2_large` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "__rem_pio2_large" := by
  chat_register_symbol_ext "__rem_pio2_large" Fn.__rem_pio2_large.fn place___rem_pio2_large Fn.__rem_pio2_large.instrs_from0 Fn.__rem_pio2_large.blocks_past Fn.__rem_pio2_large.instrs_b0
    Tables.RemPio2Large.checked, Locality.RemPio2Large.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.RemPio2Large
