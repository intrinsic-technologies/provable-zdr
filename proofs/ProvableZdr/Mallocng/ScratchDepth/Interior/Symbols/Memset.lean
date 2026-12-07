import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Memset
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Memset

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Memset
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.memset.ir place_memset).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.memset.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.memset.ir place_memset) b := by
  have inside : b < 14 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.memset.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.memset.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 14, (4,4) ∈ entryMap (Fn.memset.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `memset` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "memset" := by
  register_symbol "memset" Fn.memset.fn place_memset Fn.memset.instrs_from0 Fn.memset.blocks_past Fn.memset.instrs_b0
    Tables.Memset.checked, Locality.Memset.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Memset
