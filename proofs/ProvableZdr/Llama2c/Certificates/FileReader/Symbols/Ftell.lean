import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.Ftell
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalSeek

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Ftell
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.ftell.ir place_ftell).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.ftell.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.ftell.ir place_ftell) b := by
  have inside : b < 7 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.ftell.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.ftell.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 7, (4,4) ∈ entryMap (Fn.ftell.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `ftell` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "ftell" := by
  file_register_symbol "ftell" Fn.ftell.fn place_ftell Fn.ftell.instrs_from0,
    Fn.ftell.blocks_past Fn.ftell.instrs_b0
    Tables.Ftell.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.ftell.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Ftell
