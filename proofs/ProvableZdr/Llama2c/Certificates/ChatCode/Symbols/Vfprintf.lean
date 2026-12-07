import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Vfprintf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Vfprintf

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vfprintf
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.vfprintf.ir place_vfprintf).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.vfprintf.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.vfprintf.ir place_vfprintf) b := by
  have inside : b < 27 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.vfprintf.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.vfprintf.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 27, (4,4) ∈ entryMap (Fn.vfprintf.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `vfprintf` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "vfprintf" := by
  chat_register_symbol_ext "vfprintf" Fn.vfprintf.fn place_vfprintf Fn.vfprintf.instrs_from0 Fn.vfprintf.blocks_past Fn.vfprintf.instrs_b0
    Tables.Vfprintf.checked, Locality.Vfprintf.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vfprintf
