import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StdioWrite
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalWrite

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdioWrite
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__stdio_write.ir place___stdio_write).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__stdio_write.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__stdio_write.ir place___stdio_write) b := by
  have inside : b < 17 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__stdio_write.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__stdio_write.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 17, (4,4) ∈ entryMap (Fn.__stdio_write.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__stdio_write` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__stdio_write" := by
  chat_register_symbol "__stdio_write" Fn.__stdio_write.fn place___stdio_write Fn.__stdio_write.instrs_from0 Fn.__stdio_write.blocks_past Fn.__stdio_write.instrs_b0
    Tables.StdioWrite.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__stdio_write.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdioWrite
