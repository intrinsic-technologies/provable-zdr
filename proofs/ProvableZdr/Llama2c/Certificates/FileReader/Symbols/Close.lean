import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.Close
import ProvableZdr.Llama2c.Certificates.FileReader.Locality.Close

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Close
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.close.ir place_close).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.close.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.close.ir place_close) b := by
  have inside : b < 4 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.close.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.close.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 4, (4,4) ∈ entryMap (Fn.close.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `close` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "close" := by
  file_register_symbol "close" Fn.close.fn place_close Fn.close.instrs_from0,
    Fn.close.blocks_past Fn.close.instrs_b0
    Tables.Close.checked, ProvableZdr.Llama2c.Certificates.FileReader.Locality.Close.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Close
