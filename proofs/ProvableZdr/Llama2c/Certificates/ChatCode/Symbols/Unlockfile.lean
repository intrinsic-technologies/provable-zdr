import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Unlockfile
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalFlush

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Unlockfile
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__unlockfile.ir place___unlockfile).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__unlockfile.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__unlockfile.ir place___unlockfile) b := by
  have inside : b < 8 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__unlockfile.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__unlockfile.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 8, (4,4) ∈ entryMap (Fn.__unlockfile.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__unlockfile` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__unlockfile" := by
  chat_register_symbol "__unlockfile" Fn.__unlockfile.fn place___unlockfile Fn.__unlockfile.instrs_from0 Fn.__unlockfile.blocks_past Fn.__unlockfile.instrs_b0
    Tables.Unlockfile.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__unlockfile.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Unlockfile
