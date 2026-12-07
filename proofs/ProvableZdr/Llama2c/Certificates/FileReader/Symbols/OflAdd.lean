import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.OflAdd
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalOpenFrame

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.OflAdd
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__ofl_add.ir place___ofl_add).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__ofl_add.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__ofl_add.ir place___ofl_add) b := by
  have inside : b < 5 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__ofl_add.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__ofl_add.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 5, (4,4) ∈ entryMap (Fn.__ofl_add.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `__ofl_add` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "__ofl_add" := by
  file_register_symbol "__ofl_add" Fn.__ofl_add.fn place___ofl_add Fn.__ofl_add.instrs_from0,
    Fn.__ofl_add.blocks_past Fn.__ofl_add.instrs_b0
    Tables.OflAdd.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__ofl_add.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.OflAdd
