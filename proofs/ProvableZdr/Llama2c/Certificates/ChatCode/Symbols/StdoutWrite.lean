import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StdoutWrite
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalWrite

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdoutWrite
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__stdout_write.ir place___stdout_write).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__stdout_write.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__stdout_write.ir place___stdout_write) b := by
  have inside : b < 7 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__stdout_write.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__stdout_write.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 7, (4,4) ∈ entryMap (Fn.__stdout_write.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__stdout_write` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__stdout_write" := by
  chat_register_symbol "__stdout_write" Fn.__stdout_write.fn place___stdout_write Fn.__stdout_write.instrs_from0 Fn.__stdout_write.blocks_past Fn.__stdout_write.instrs_b0
    Tables.StdoutWrite.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__stdout_write.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdoutWrite
