import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Fflush
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalFlush

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Fflush
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.fflush.ir place_fflush).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.fflush.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.fflush.ir place_fflush) b := by
  have inside : b < 40 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.fflush.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.fflush.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 40, (4,4) ∈ entryMap (Fn.fflush.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `fflush` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "fflush" := by
  chat_register_symbol "fflush" Fn.fflush.fn place_fflush Fn.fflush.instrs_from0 Fn.fflush.blocks_past Fn.fflush.instrs_b0
    Tables.Fflush.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.fflush.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Fflush
