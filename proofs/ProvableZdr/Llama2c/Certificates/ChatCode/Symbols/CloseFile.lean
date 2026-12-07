import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.CloseFile
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.CloseFile

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.CloseFile
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.close_file.ir place_close_file).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.close_file.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.close_file.ir place_close_file) b := by
  have inside : b < 10 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.close_file.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.close_file.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 10, (4,4) ∈ entryMap (Fn.close_file.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `close_file` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "close_file" := by
  chat_register_symbol "close_file" Fn.close_file.fn place_close_file Fn.close_file.instrs_from0 Fn.close_file.blocks_past Fn.close_file.instrs_b0
    Tables.CloseFile.checked, Locality.CloseFile.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.CloseFile
