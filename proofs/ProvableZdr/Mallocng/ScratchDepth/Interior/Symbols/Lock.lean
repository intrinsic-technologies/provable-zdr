import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Lock
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Lock

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Lock
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__lock.ir place___lock).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__lock.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__lock.ir place___lock) b := by
  have inside : b < 20 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__lock.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__lock.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 20, (4,4) ∈ entryMap (Fn.__lock.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__lock` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "__lock" := by
  register_symbol "__lock" Fn.__lock.fn place___lock Fn.__lock.instrs_from0 Fn.__lock.blocks_past Fn.__lock.instrs_b0
    Tables.Lock.checked, Locality.Lock.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Lock
