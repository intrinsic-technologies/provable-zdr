import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.Fdopen
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalOpenFrame

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fdopen
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__fdopen.ir place___fdopen).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__fdopen.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__fdopen.ir place___fdopen) b := by
  have inside : b < 32 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__fdopen.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__fdopen.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 32, (4,4) ∈ entryMap (Fn.__fdopen.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `__fdopen` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "__fdopen" := by
  file_register_symbol "__fdopen" Fn.__fdopen.fn place___fdopen Fn.__fdopen.instrs_from0,
    Fn.__fdopen.blocks_past Fn.__fdopen.instrs_b0
    Tables.Fdopen.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__fdopen.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fdopen
