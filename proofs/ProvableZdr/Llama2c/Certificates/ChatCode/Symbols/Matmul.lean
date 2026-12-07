import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Matmul
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Matmul

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Matmul
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.matmul.ir place_matmul).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.matmul.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.matmul.ir place_matmul) b := by
  have inside : b < 29 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.matmul.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.matmul.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 29, (4,4) ∈ entryMap (Fn.matmul.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `matmul` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "matmul" := by
  chat_register_symbol "matmul" Fn.matmul.fn place_matmul Fn.matmul.instrs_from0 Fn.matmul.blocks_past Fn.matmul.instrs_b0
    Tables.Matmul.checked, Locality.Matmul.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Matmul
