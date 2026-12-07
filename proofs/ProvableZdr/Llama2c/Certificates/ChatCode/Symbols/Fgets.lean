import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Fgets
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Fgets

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Fgets
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.fgets.ir place_fgets).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.fgets.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.fgets.ir place_fgets) b := by
  have inside : b < 37 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.fgets.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.fgets.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 37, (4,4) ∈ entryMap (Fn.fgets.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `fgets` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "fgets" := by
  chat_register_symbol "fgets" Fn.fgets.fn place_fgets Fn.fgets.instrs_from0 Fn.fgets.blocks_past Fn.fgets.instrs_b0
    Tables.Fgets.checked, Locality.Fgets.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Fgets
