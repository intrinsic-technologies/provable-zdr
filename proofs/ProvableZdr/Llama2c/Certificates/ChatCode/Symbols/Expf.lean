import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Expf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Expf

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Expf
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.expf.ir place_expf).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.expf.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.expf.ir place_expf) b := by
  have inside : b < 11 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.expf.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.expf.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 11, (4,4) ∈ entryMap (Fn.expf.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `expf` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "expf" := by
  chat_register_symbol "expf" Fn.expf.fn place_expf Fn.expf.instrs_from0 Fn.expf.blocks_past Fn.expf.instrs_b0
    Tables.Expf.checked, Locality.Expf.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Expf
