import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.ArgN
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.ArgN

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.ArgN
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.arg_n.ir place_arg_n).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.arg_n.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.arg_n.ir place_arg_n) b := by
  have inside : b < 15 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.arg_n.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.arg_n.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 15, (4,4) ∈ entryMap (Fn.arg_n.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `arg_n` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "arg_n" := by
  chat_register_symbol "arg_n" Fn.arg_n.fn place_arg_n Fn.arg_n.instrs_from0 Fn.arg_n.blocks_past Fn.arg_n.instrs_b0
    Tables.ArgN.checked, Locality.ArgN.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.ArgN
