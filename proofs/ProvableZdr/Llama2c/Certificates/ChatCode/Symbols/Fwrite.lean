import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Fwrite
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Fwrite

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Fwrite
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.fwrite.ir place_fwrite).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.fwrite.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.fwrite.ir place_fwrite) b := by
  have inside : b < 12 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.fwrite.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.fwrite.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 12, (4,4) ∈ entryMap (Fn.fwrite.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `fwrite` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "fwrite" := by
  chat_register_symbol "fwrite" Fn.fwrite.fn place_fwrite Fn.fwrite.instrs_from0 Fn.fwrite.blocks_past Fn.fwrite.instrs_b0
    Tables.Fwrite.checked, Locality.Fwrite.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Fwrite
