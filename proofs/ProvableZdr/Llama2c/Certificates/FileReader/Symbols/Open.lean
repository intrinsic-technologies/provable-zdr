import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.Open
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalOpen

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Open
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.open_.ir place_open_).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.open_.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.open_.ir place_open_) b := by
  have inside : b < 10 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.open_.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.open_.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 10, (4,4) ∈ entryMap (Fn.open_.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `open` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "open" := by
  file_register_symbol "open" Fn.open_.fn place_open_ Fn.open_.instrs_from0,
    Fn.open_.blocks_past Fn.open_.instrs_b0
    Tables.Open.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.open_.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Open
