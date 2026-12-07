import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Bsearch
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Bsearch

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Bsearch
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.bsearch.ir place_bsearch).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.bsearch.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.bsearch.ir place_bsearch) b := by
  have inside : b < 9 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.bsearch.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.bsearch.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 9, (4,4) ∈ entryMap (Fn.bsearch.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `bsearch` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "bsearch" := by
  chat_register_symbol "bsearch" Fn.bsearch.fn place_bsearch Fn.bsearch.instrs_from0 Fn.bsearch.blocks_past Fn.bsearch.instrs_b0
    Tables.Bsearch.checked, Locality.Bsearch.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Bsearch
