import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Strcmp
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Strcmp

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Strcmp
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.strcmp.ir place_strcmp).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.strcmp.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.strcmp.ir place_strcmp) b := by
  have inside : b < 6 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.strcmp.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.strcmp.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 6, (4,4) ∈ entryMap (Fn.strcmp.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `strcmp` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "strcmp" := by
  chat_register_symbol "strcmp" Fn.strcmp.fn place_strcmp Fn.strcmp.instrs_from0 Fn.strcmp.blocks_past Fn.strcmp.instrs_b0
    Tables.Strcmp.checked, Locality.Strcmp.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Strcmp
