import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.Strchrnul
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalReader

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Strchrnul
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__strchrnul.ir place___strchrnul).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__strchrnul.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__strchrnul.ir place___strchrnul) b := by
  have inside : b < 15 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__strchrnul.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__strchrnul.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 15, (4,4) ∈ entryMap (Fn.__strchrnul.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `__strchrnul` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "__strchrnul" := by
  file_register_symbol "__strchrnul" Fn.__strchrnul.fn place___strchrnul Fn.__strchrnul.instrs_from0,
    Fn.__strchrnul.blocks_past Fn.__strchrnul.instrs_b0
    Tables.Strchrnul.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__strchrnul.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Strchrnul
