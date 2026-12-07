import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Munmap
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Munmap

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Munmap
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__munmap.ir place___munmap).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__munmap.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__munmap.ir place___munmap) b := by
  have inside : b < 5 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__munmap.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__munmap.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 5, (4,4) ∈ entryMap (Fn.__munmap.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__munmap` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "__munmap" := by
  register_symbol "__munmap" Fn.__munmap.fn place___munmap Fn.__munmap.instrs_from0 Fn.__munmap.blocks_past Fn.__munmap.instrs_b0
    Tables.Munmap.checked, Locality.Munmap.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Munmap
