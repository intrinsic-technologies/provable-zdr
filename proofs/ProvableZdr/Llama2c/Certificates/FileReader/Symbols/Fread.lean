import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.Fread
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalRead

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fread
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.fread.ir place_fread).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.fread.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.fread.ir place_fread) b := by
  have inside : b < 22 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.fread.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.fread.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 22, (4,4) ∈ entryMap (Fn.fread.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `fread` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "fread" := by
  file_register_symbol "fread" Fn.fread.fn place_fread Fn.fread.instrs_from0,
    Fn.fread.blocks_past Fn.fread.instrs_b0
    Tables.Fread.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.fread.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fread
