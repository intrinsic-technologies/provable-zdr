import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.Fseek
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalSeek

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fseek
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.fseek.ir place_fseek).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.fseek.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.fseek.ir place_fseek) b := by
  have inside : b < 7 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.fseek.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.fseek.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 7, (4,4) ∈ entryMap (Fn.fseek.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `fseek` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "fseek" := by
  file_register_symbol "fseek" Fn.fseek.fn place_fseek Fn.fseek.instrs_from0,
    Fn.fseek.blocks_past Fn.fseek.instrs_b0
    Tables.Fseek.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.fseek.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fseek
