import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sqrtf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Sqrtf

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Sqrtf
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.sqrtf.ir place_sqrtf).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.sqrtf.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.sqrtf.ir place_sqrtf) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.sqrtf.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.sqrtf.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.sqrtf.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `sqrtf` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "sqrtf" := by
  chat_register_symbol "sqrtf" Fn.sqrtf.fn place_sqrtf Fn.sqrtf.instrs_from0 Fn.sqrtf.blocks_past Fn.sqrtf.instrs_b0
    Tables.Sqrtf.checked, Locality.Sqrtf.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Sqrtf
