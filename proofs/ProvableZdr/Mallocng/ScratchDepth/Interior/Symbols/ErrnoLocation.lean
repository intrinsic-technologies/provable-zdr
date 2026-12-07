import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.ErrnoLocation
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.ErrnoLocation

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.ErrnoLocation
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__errno_location.ir place___errno_location).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__errno_location.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__errno_location.ir place___errno_location) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__errno_location.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__errno_location.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.__errno_location.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__errno_location` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "__errno_location" := by
  register_symbol "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.instrs_from0 Fn.__errno_location.blocks_past Fn.__errno_location.instrs_b0
    Tables.ErrnoLocation.checked, Locality.ErrnoLocation.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.ErrnoLocation
