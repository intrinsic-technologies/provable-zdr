import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.UnlistLockedFile
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalClose

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.UnlistLockedFile
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__unlist_locked_file.ir place___unlist_locked_file).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__unlist_locked_file.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__unlist_locked_file.ir place___unlist_locked_file) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__unlist_locked_file.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__unlist_locked_file.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.__unlist_locked_file.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `__unlist_locked_file` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "__unlist_locked_file" := by
  file_register_symbol "__unlist_locked_file" Fn.__unlist_locked_file.fn place___unlist_locked_file Fn.__unlist_locked_file.instrs_from0,
    Fn.__unlist_locked_file.blocks_past Fn.__unlist_locked_file.instrs_b0
    Tables.UnlistLockedFile.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__unlist_locked_file.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.UnlistLockedFile
