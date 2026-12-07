import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Scalbn
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Scalbn

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Scalbn
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.scalbn.ir place_scalbn).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.scalbn.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.scalbn.ir place_scalbn) b := by
  have inside : b < 9 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.scalbn.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.scalbn.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 9, (4,4) ∈ entryMap (Fn.scalbn.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `scalbn` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "scalbn" := by
  chat_register_symbol "scalbn" Fn.scalbn.fn place_scalbn Fn.scalbn.instrs_from0 Fn.scalbn.blocks_past Fn.scalbn.instrs_b0
    Tables.Scalbn.checked, Locality.Scalbn.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Scalbn
