import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.DeregisterTmClones
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.DeregisterTmClones

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.DeregisterTmClones
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.deregister_tm_clones.ir place_deregister_tm_clones).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.deregister_tm_clones.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.deregister_tm_clones.ir place_deregister_tm_clones) b := by
  have inside : b < 4 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.deregister_tm_clones.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.deregister_tm_clones.funcInstrs code (fun _ h => h)).block b body found).entry]
  exact live_or_dead_of_list (n := 4) (blocks := [2])
    (by kernel_rfl) (by decide +kernel) inside

/-- The linked `deregister_tm_clones` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "deregister_tm_clones" := by
  chat_register_symbol_ext "deregister_tm_clones" Fn.deregister_tm_clones.fn place_deregister_tm_clones Fn.deregister_tm_clones.instrs_from0 Fn.deregister_tm_clones.blocks_past Fn.deregister_tm_clones.instrs_b0
    Tables.DeregisterTmClones.checked, Locality.DeregisterTmClones.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.DeregisterTmClones
