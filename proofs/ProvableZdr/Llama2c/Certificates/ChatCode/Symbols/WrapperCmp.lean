import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.WrapperCmp
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.WrapperCmp

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.WrapperCmp
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.wrapper_cmp.ir place_wrapper_cmp).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.wrapper_cmp.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.wrapper_cmp.ir place_wrapper_cmp) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.wrapper_cmp.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.wrapper_cmp.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.wrapper_cmp.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `wrapper_cmp` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "wrapper_cmp" := by
  chat_register_symbol "wrapper_cmp" Fn.wrapper_cmp.fn place_wrapper_cmp Fn.wrapper_cmp.instrs_from0 Fn.wrapper_cmp.blocks_past Fn.wrapper_cmp.instrs_b0
    Tables.WrapperCmp.checked, Locality.WrapperCmp.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.WrapperCmp
