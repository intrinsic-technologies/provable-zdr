import ProvableZdr.Mallocng.ScratchDepth.Interior.DeadEntry
import ProvableZdr.Llama2c.Img.Link
import ProvableZdr.Llama2c.Img.Fn.free.Instrs
import ProvableZdr.Llama2c.Img.Fn.__libc_free.Instrs
import ProvableZdr.Llama2c.Img.Fn.get_meta.Instrs
import ProvableZdr.Llama2c.Img.Fn.nontrivial_free.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.FreeEntry

open X86Proofs X86Proofs.VM X86Proofs.Lift ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- Every in-range free block either retains RSP or is excluded by `DeadBlock.noWalk`. -/
theorem free (b : Nat) (present : ((Fn.free.ir place_free).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.free.funcInstrs code (fun _ h => h)).instrs b).map ∨
      DeadBlock (Fn.free.ir place_free) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro past
    rw [Fn.free.blocks_past _ b past] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.free.funcInstrs code (fun _ h => h)).block b body found).entry]
  have check : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.free.live i.val) := by decide +kernel
  exact .inl (check ⟨b, inside⟩)

/-- Every in-range __libc_free block either retains RSP or is excluded by `DeadBlock.noWalk`. -/
theorem libcFree (b : Nat) (present : ((Fn.__libc_free.ir place___libc_free).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__libc_free.funcInstrs code (fun _ h => h)).instrs b).map ∨
      DeadBlock (Fn.__libc_free.ir place___libc_free) b := by
  have inside : b < 39 := by
    apply Nat.lt_of_not_ge
    intro past
    rw [Fn.__libc_free.blocks_past _ b past] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__libc_free.funcInstrs code (fun _ h => h)).block b body found).entry]
  have check : ∀ i : Fin 39, (4,4) ∈ entryMap (Fn.__libc_free.live i.val) ∨ i.val = 9 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 16 ∨ i.val = 23 ∨ i.val = 25 ∨ i.val = 27 := by decide +kernel
  rcases check ⟨b, inside⟩ with live | eqn | eqn | eqn | eqn | eqn | eqn | eqn
  · exact .inl live
  · change b = 9 at eqn
    subst b
    exact .inr (.trap (k := 9) _ rfl rfl)
  · change b = 11 at eqn
    subst b
    exact .inr (.trap (k := 11) _ rfl rfl)
  · change b = 13 at eqn
    subst b
    exact .inr (.trap (k := 13) _ rfl rfl)
  · change b = 16 at eqn
    subst b
    exact .inr (.trap (k := 16) _ rfl rfl)
  · change b = 23 at eqn
    subst b
    exact .inr (.trap (k := 23) _ rfl rfl)
  · change b = 25 at eqn
    subst b
    exact .inr (.trap (k := 25) _ rfl rfl)
  · change b = 27 at eqn
    subst b
    exact .inr (.trap (k := 27) _ rfl rfl)

/-- Every in-range get_meta block either retains RSP or is excluded by `DeadBlock.noWalk`. -/
theorem getMeta (b : Nat) (present : ((Fn.get_meta.ir place_get_meta).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.get_meta.funcInstrs code (fun _ h => h)).instrs b).map ∨
      DeadBlock (Fn.get_meta.ir place_get_meta) b := by
  have inside : b < 28 := by
    apply Nat.lt_of_not_ge
    intro past
    rw [Fn.get_meta.blocks_past _ b past] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.get_meta.funcInstrs code (fun _ h => h)).block b body found).entry]
  have check : ∀ i : Fin 28, (4,4) ∈ entryMap (Fn.get_meta.live i.val) ∨ i.val = 1 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 ∨ i.val = 16 ∨ i.val = 19 ∨ i.val = 21 ∨ i.val = 23 ∨ i.val = 26 := by decide +kernel
  rcases check ⟨b, inside⟩ with live | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn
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

/-- Every in-range nontrivial_free block either retains RSP or is excluded by `DeadBlock.noWalk`. -/
theorem nontrivialFree (b : Nat) (present : ((Fn.nontrivial_free.ir place_nontrivial_free).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.nontrivial_free.funcInstrs code (fun _ h => h)).instrs b).map ∨
      DeadBlock (Fn.nontrivial_free.ir place_nontrivial_free) b := by
  have inside : b < 68 := by
    apply Nat.lt_of_not_ge
    intro past
    rw [Fn.nontrivial_free.blocks_past _ b past] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.nontrivial_free.funcInstrs code (fun _ h => h)).block b body found).entry]
  have check : ∀ i : Fin 68, (4,4) ∈ entryMap (Fn.nontrivial_free.live i.val) ∨ i.val = 4 ∨ i.val = 7 ∨ i.val = 9 ∨ i.val = 38 ∨ i.val = 55 := by decide +kernel
  rcases check ⟨b, inside⟩ with live | eqn | eqn | eqn | eqn | eqn
  · exact .inl live
  · change b = 4 at eqn
    subst b
    exact .inr (.trap (k := 4) _ rfl rfl)
  · change b = 7 at eqn
    subst b
    exact .inr (.trap (k := 7) _ rfl rfl)
  · change b = 9 at eqn
    subst b
    exact .inr (.trap (k := 9) _ rfl rfl)
  · change b = 38 at eqn
    subst b
    exact .inr (.trap (k := 38) _ rfl rfl)
  · change b = 55 at eqn
    subst b
    exact .inr (.trap (k := 55) _ rfl rfl)

end ProvableZdr.Mallocng.ScratchDepth.Interior.FreeEntry
