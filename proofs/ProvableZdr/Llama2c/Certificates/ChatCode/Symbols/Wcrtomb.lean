import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Wcrtomb
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Wcrtomb

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Wcrtomb
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.wcrtomb.ir place_wcrtomb).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.wcrtomb.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.wcrtomb.ir place_wcrtomb) b := by
  have inside : b < 18 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.wcrtomb.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.wcrtomb.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 18, (4,4) ∈ entryMap (Fn.wcrtomb.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `wcrtomb` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "wcrtomb" := by
  chat_register_symbol "wcrtomb" Fn.wcrtomb.fn place_wcrtomb Fn.wcrtomb.instrs_from0 Fn.wcrtomb.blocks_past Fn.wcrtomb.instrs_b0
    Tables.Wcrtomb.checked, Locality.Wcrtomb.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Wcrtomb
