import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Forward
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Forward

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Forward
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.forward.ir place_forward).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.forward.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.forward.ir place_forward) b := by
  have inside : b < 233 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.forward.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.forward.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 233, (4,4) ∈ entryMap (Fn.forward.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `forward` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "forward" := by
  chat_register_symbol_ext "forward" Fn.forward.fn place_forward Fn.forward.instrs_from0 Fn.forward.blocks_past Fn.forward.instrs_b0
    Tables.Forward.checked, Locality.Forward.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Forward
