import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Calloc
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Calloc

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Calloc
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.calloc.ir place_calloc).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.calloc.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.calloc.ir place_calloc) b := by
  have inside : b < 23 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.calloc.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.calloc.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 23, (4,4) ∈ entryMap (Fn.calloc.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `calloc` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "calloc" := by
  register_symbol "calloc" Fn.calloc.fn place_calloc Fn.calloc.instrs_from0 Fn.calloc.blocks_past Fn.calloc.instrs_b0
    Tables.Calloc.checked, Locality.Calloc.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Calloc
