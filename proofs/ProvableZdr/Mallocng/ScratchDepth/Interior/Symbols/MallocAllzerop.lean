import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.MallocAllzerop
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.MallocAllzerop

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.MallocAllzerop
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__malloc_allzerop.ir place___malloc_allzerop).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__malloc_allzerop.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__malloc_allzerop.ir place___malloc_allzerop) b := by
  have inside : b < 34 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__malloc_allzerop.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__malloc_allzerop.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 34, (4,4) ∈ entryMap (Fn.__malloc_allzerop.live i.val) ∨ i.val = 1 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 ∨ i.val = 16 ∨ i.val = 19 ∨ i.val = 21 ∨ i.val = 23 ∨ i.val = 26 := by decide +kernel
  rcases finite ⟨b,inside⟩ with live | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn
  · exact .inl live
  · change b = 1 at eqn
    subst b
    exact .inr (.trap (k := 1) _ rfl rfl)
  · change b = 4 at eqn
    subst b
    exact .inr (.trap (k := 4) _ rfl rfl)
  · change b = 6 at eqn
    subst b
    exact .inr (.trap (k := 6) _ rfl rfl)
  · change b = 8 at eqn
    subst b
    exact .inr (.trap (k := 8) _ rfl rfl)
  · change b = 10 at eqn
    subst b
    exact .inr (.trap (k := 10) _ rfl rfl)
  · change b = 12 at eqn
    subst b
    exact .inr (.trap (k := 12) _ rfl rfl)
  · change b = 14 at eqn
    subst b
    exact .inr (.trap (k := 14) _ rfl rfl)
  · change b = 16 at eqn
    subst b
    exact .inr (.trap (k := 16) _ rfl rfl)
  · change b = 19 at eqn
    subst b
    exact .inr (.trap (k := 19) _ rfl rfl)
  · change b = 21 at eqn
    subst b
    exact .inr (.jump (k := 23) _ rfl rfl (.trap (k := 23) _ rfl rfl))
  · change b = 23 at eqn
    subst b
    exact .inr (.trap (k := 23) _ rfl rfl)
  · change b = 26 at eqn
    subst b
    exact .inr (.trap (k := 26) _ rfl rfl)

/-- The linked `__malloc_allzerop` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "__malloc_allzerop" := by
  register_symbol "__malloc_allzerop" Fn.__malloc_allzerop.fn place___malloc_allzerop Fn.__malloc_allzerop.instrs_from0 Fn.__malloc_allzerop.blocks_past Fn.__malloc_allzerop.instrs_b0
    Tables.MallocAllzerop.checked, Locality.MallocAllzerop.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.MallocAllzerop
