import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Malloc
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Malloc

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Malloc
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.malloc.ir place_malloc).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.malloc.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.malloc.ir place_malloc) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.malloc.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.malloc.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.malloc.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `malloc` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "malloc" := by
  register_symbol "malloc" Fn.malloc.fn place_malloc Fn.malloc.instrs_from0 Fn.malloc.blocks_past Fn.malloc.instrs_b0
    Tables.Malloc.checked, Locality.Malloc.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Malloc
