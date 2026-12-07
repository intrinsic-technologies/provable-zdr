import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.Strchr
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalReader

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Strchr
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.strchr.ir place_strchr).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.strchr.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.strchr.ir place_strchr) b := by
  have inside : b < 2 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.strchr.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.strchr.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 2, (4,4) ∈ entryMap (Fn.strchr.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `strchr` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "strchr" := by
  file_register_symbol "strchr" Fn.strchr.fn place_strchr Fn.strchr.instrs_from0,
    Fn.strchr.blocks_past Fn.strchr.instrs_b0
    Tables.Strchr.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.strchr.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Strchr
