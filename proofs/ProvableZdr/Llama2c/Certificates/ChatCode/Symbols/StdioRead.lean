import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StdioRead
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalRead

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdioRead
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__stdio_read.ir place___stdio_read).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__stdio_read.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__stdio_read.ir place___stdio_read) b := by
  have inside : b < 15 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__stdio_read.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__stdio_read.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 15, (4,4) ∈ entryMap (Fn.__stdio_read.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__stdio_read` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__stdio_read" := by
  chat_register_symbol "__stdio_read" Fn.__stdio_read.fn place___stdio_read Fn.__stdio_read.instrs_from0 Fn.__stdio_read.blocks_past Fn.__stdio_read.instrs_b0
    Tables.StdioRead.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__stdio_read.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdioRead
