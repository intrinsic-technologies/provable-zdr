import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Strerror
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Strerror

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Strerror
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.strerror.ir place_strerror).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.strerror.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.strerror.ir place_strerror) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.strerror.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.strerror.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.strerror.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `strerror` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "strerror" := by
  chat_register_symbol "strerror" Fn.strerror.fn place_strerror Fn.strerror.instrs_from0 Fn.strerror.blocks_past Fn.strerror.instrs_b0
    Tables.Strerror.checked, Locality.Strerror.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Strerror
