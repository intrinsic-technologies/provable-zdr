import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Strcpy
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Strcpy

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Strcpy
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.strcpy.ir place_strcpy).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.strcpy.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.strcpy.ir place_strcpy) b := by
  have inside : b < 2 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.strcpy.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.strcpy.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 2, (4,4) ∈ entryMap (Fn.strcpy.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `strcpy` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "strcpy" := by
  chat_register_symbol "strcpy" Fn.strcpy.fn place_strcpy Fn.strcpy.instrs_from0 Fn.strcpy.blocks_past Fn.strcpy.instrs_b0
    Tables.Strcpy.checked, Locality.Strcpy.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Strcpy
