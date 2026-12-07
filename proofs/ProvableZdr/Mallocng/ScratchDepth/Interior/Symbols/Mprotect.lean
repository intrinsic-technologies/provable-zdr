import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Mprotect
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Mprotect

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Mprotect
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__mprotect.ir place___mprotect).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__mprotect.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__mprotect.ir place___mprotect) b := by
  have inside : b < 4 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__mprotect.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__mprotect.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 4, (4,4) ∈ entryMap (Fn.__mprotect.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__mprotect` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "__mprotect" := by
  register_symbol "__mprotect" Fn.__mprotect.fn place___mprotect Fn.__mprotect.instrs_from0 Fn.__mprotect.blocks_past Fn.__mprotect.instrs_b0
    Tables.Mprotect.checked, Locality.Mprotect.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Mprotect
