import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Unlock
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Unlock

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Unlock
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__unlock.ir place___unlock).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__unlock.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__unlock.ir place___unlock) b := by
  have inside : b < 9 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__unlock.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__unlock.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 9, (4,4) ∈ entryMap (Fn.__unlock.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__unlock` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "__unlock" := by
  register_symbol "__unlock" Fn.__unlock.fn place___unlock Fn.__unlock.instrs_from0 Fn.__unlock.blocks_past Fn.__unlock.instrs_b0
    Tables.Unlock.checked, Locality.Unlock.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Unlock
