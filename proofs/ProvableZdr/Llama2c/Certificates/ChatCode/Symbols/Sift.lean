import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sift
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Sift

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Sift
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.sift.ir place_sift).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.sift.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.sift.ir place_sift) b := by
  have inside : b < 14 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.sift.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.sift.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 14, (4,4) ∈ entryMap (Fn.sift.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `sift` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "sift" := by
  chat_register_symbol_ext "sift" Fn.sift.fn place_sift Fn.sift.instrs_from0 Fn.sift.blocks_past Fn.sift.instrs_b0
    Tables.Sift.checked, Locality.Sift.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Sift
