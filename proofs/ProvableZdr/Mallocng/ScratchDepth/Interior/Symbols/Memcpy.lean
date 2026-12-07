import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Memcpy
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Memcpy

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Memcpy
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.memcpy.ir place_memcpy).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.memcpy.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.memcpy.ir place_memcpy) b := by
  have inside : b < 8 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.memcpy.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.memcpy.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 8, (4,4) ∈ entryMap (Fn.memcpy.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `memcpy` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "memcpy" := by
  register_symbol "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.instrs_from0 Fn.memcpy.blocks_past Fn.memcpy.instrs_b0
    Tables.Memcpy.checked, Locality.Memcpy.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Memcpy
