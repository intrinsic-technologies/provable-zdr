import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Shgetc
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Shgetc

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Shgetc
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__shgetc.ir place___shgetc).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__shgetc.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__shgetc.ir place___shgetc) b := by
  have inside : b < 10 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__shgetc.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__shgetc.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 10, (4,4) ∈ entryMap (Fn.__shgetc.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__shgetc` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__shgetc" := by
  chat_register_symbol "__shgetc" Fn.__shgetc.fn place___shgetc Fn.__shgetc.instrs_from0 Fn.__shgetc.blocks_past Fn.__shgetc.instrs_b0
    Tables.Shgetc.checked, Locality.Shgetc.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Shgetc
