import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.Fopen
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalOpenFrame

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fopen
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.fopen.ir place_fopen).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.fopen.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.fopen.ir place_fopen) b := by
  have inside : b < 19 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.fopen.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.fopen.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 19, (4,4) ∈ entryMap (Fn.fopen.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `fopen` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "fopen" := by
  file_register_symbol "fopen" Fn.fopen.fn place_fopen Fn.fopen.instrs_from0,
    Fn.fopen.blocks_past Fn.fopen.instrs_b0
    Tables.Fopen.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.fopen.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fopen
