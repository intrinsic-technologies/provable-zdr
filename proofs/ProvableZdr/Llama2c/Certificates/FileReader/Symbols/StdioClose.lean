import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.StdioClose
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalClose

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.StdioClose
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__stdio_close.ir place___stdio_close).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__stdio_close.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__stdio_close.ir place___stdio_close) b := by
  have inside : b < 5 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__stdio_close.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__stdio_close.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 5, (4,4) ∈ entryMap (Fn.__stdio_close.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `__stdio_close` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "__stdio_close" := by
  file_register_symbol "__stdio_close" Fn.__stdio_close.fn place___stdio_close Fn.__stdio_close.instrs_from0,
    Fn.__stdio_close.blocks_past Fn.__stdio_close.instrs_b0
    Tables.StdioClose.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__stdio_close.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.StdioClose
