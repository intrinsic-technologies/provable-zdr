import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sprintf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Sprintf

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Sprintf
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.sprintf.ir place_sprintf).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.sprintf.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.sprintf.ir place_sprintf) b := by
  have inside : b < 4 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.sprintf.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.sprintf.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 4, (4,4) ∈ entryMap (Fn.sprintf.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `sprintf` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "sprintf" := by
  chat_register_symbol "sprintf" Fn.sprintf.fn place_sprintf Fn.sprintf.instrs_from0 Fn.sprintf.blocks_past Fn.sprintf.instrs_b0
    Tables.Sprintf.checked, Locality.Sprintf.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Sprintf
