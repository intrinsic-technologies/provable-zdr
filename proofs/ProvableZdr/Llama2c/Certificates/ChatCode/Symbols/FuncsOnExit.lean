import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.FuncsOnExit
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.FuncsOnExit

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.FuncsOnExit
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__funcs_on_exit.ir place___funcs_on_exit).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__funcs_on_exit.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__funcs_on_exit.ir place___funcs_on_exit) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__funcs_on_exit.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__funcs_on_exit.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.__funcs_on_exit.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__funcs_on_exit` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__funcs_on_exit" := by
  chat_register_symbol "__funcs_on_exit" Fn.__funcs_on_exit.fn place___funcs_on_exit Fn.__funcs_on_exit.instrs_from0 Fn.__funcs_on_exit.blocks_past Fn.__funcs_on_exit.instrs_b0
    Tables.FuncsOnExit.checked, Locality.FuncsOnExit.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.FuncsOnExit
