import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Wctomb
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Wctomb

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Wctomb
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.wctomb.ir place_wctomb).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.wctomb.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.wctomb.ir place_wctomb) b := by
  have inside : b < 4 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.wctomb.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.wctomb.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 4, (4,4) ∈ entryMap (Fn.wctomb.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `wctomb` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "wctomb" := by
  chat_register_symbol "wctomb" Fn.wctomb.fn place_wctomb Fn.wctomb.instrs_from0 Fn.wctomb.blocks_past Fn.wctomb.instrs_b0
    Tables.Wctomb.checked, Locality.Wctomb.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Wctomb
