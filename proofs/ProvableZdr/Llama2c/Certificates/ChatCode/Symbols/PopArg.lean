import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.PopArg
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.PopArg

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.PopArg
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.pop_arg.ir place_pop_arg).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.pop_arg.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.pop_arg.ir place_pop_arg) b := by
  have inside : b < 36 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.pop_arg.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.pop_arg.funcInstrs code (fun _ h => h)).block b body found).entry]
  exact live_or_dead_of_list (n := 36) (blocks := [30, 31, 32, 33, 34])
    (by kernel_rfl) (by decide +kernel) inside

/-- The linked `pop_arg` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "pop_arg" := by
  chat_register_symbol_ext "pop_arg" Fn.pop_arg.fn place_pop_arg Fn.pop_arg.instrs_from0 Fn.pop_arg.blocks_past Fn.pop_arg.instrs_b0
    Tables.PopArg.checked, Locality.PopArg.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.PopArg
