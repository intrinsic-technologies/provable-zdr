import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Cycle
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Cycle

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Cycle
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.cycle.ir place_cycle).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.cycle.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.cycle.ir place_cycle) b := by
  have inside : b < 11 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.cycle.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.cycle.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 11, (4,4) ∈ entryMap (Fn.cycle.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `cycle` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "cycle" := by
  chat_register_symbol_ext "cycle" Fn.cycle.fn place_cycle Fn.cycle.instrs_from0 Fn.cycle.blocks_past Fn.cycle.instrs_b0
    Tables.Cycle.checked, Locality.Cycle.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Cycle
