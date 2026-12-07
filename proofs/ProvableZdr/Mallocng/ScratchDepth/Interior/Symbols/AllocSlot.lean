import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.AllocSlot
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.AllocSlot

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.AllocSlot
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.alloc_slot.ir place_alloc_slot).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.alloc_slot.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.alloc_slot.ir place_alloc_slot) b := by
  have inside : b < 137 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.alloc_slot.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.alloc_slot.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 137, (4,4) ∈ entryMap (Fn.alloc_slot.live i.val) ∨ i.val = 10 ∨ i.val = 14 ∨ i.val = 72 ∨ i.val = 74 ∨ i.val = 114 ∨ i.val = 118 := by decide +kernel
  rcases finite ⟨b,inside⟩ with live | eqn | eqn | eqn | eqn | eqn | eqn
  · exact .inl live
  · change b = 10 at eqn
    subst b
    exact .inr (.trap (k := 10) _ rfl rfl)
  · change b = 14 at eqn
    subst b
    exact .inr (.trap (k := 14) _ rfl rfl)
  · change b = 72 at eqn
    subst b
    exact .inr (.trap (k := 72) _ rfl rfl)
  · change b = 74 at eqn
    subst b
    exact .inr (.trap (k := 74) _ rfl rfl)
  · change b = 114 at eqn
    subst b
    exact .inr (.trap (k := 114) _ rfl rfl)
  · change b = 118 at eqn
    subst b
    exact .inr (.trap (k := 118) _ rfl rfl)

/-- The linked `alloc_slot` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "alloc_slot" := by
  register_symbol "alloc_slot" Fn.alloc_slot.fn place_alloc_slot Fn.alloc_slot.instrs_from0 Fn.alloc_slot.blocks_past Fn.alloc_slot.instrs_b0
    Tables.AllocSlot.checked, Locality.AllocSlot.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.AllocSlot
