import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.LibcRealloc
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.LibcRealloc

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.LibcRealloc
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__libc_realloc.ir place___libc_realloc).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__libc_realloc.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__libc_realloc.ir place___libc_realloc) b := by
  have inside : b < 82 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__libc_realloc.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__libc_realloc.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 82, (4,4) ∈ entryMap (Fn.__libc_realloc.live i.val) ∨ i.val = 3 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 ∨ i.val = 16 ∨ i.val = 18 ∨ i.val = 21 ∨ i.val = 23 ∨ i.val = 26 ∨ i.val = 29 ∨ i.val = 32 ∨ i.val = 34 ∨ i.val = 36 ∨ i.val = 64 ∨ i.val = 66 ∨ i.val = 68 ∨ i.val = 73 := by decide +kernel
  rcases finite ⟨b,inside⟩ with live | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn
  · exact .inl live
  · change b = 3 at eqn
    subst b
    exact .inr (.trap (k := 3) _ rfl rfl)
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
  · change b = 18 at eqn
    subst b
    exact .inr (.trap (k := 18) _ rfl rfl)
  · change b = 21 at eqn
    subst b
    exact .inr (.trap (k := 21) _ rfl rfl)
  · change b = 23 at eqn
    subst b
    exact .inr (.jump (k := 26) _ rfl rfl (.trap (k := 26) _ rfl rfl))
  · change b = 26 at eqn
    subst b
    exact .inr (.trap (k := 26) _ rfl rfl)
  · change b = 29 at eqn
    subst b
    exact .inr (.trap (k := 29) _ rfl rfl)
  · change b = 32 at eqn
    subst b
    exact .inr (.trap (k := 32) _ rfl rfl)
  · change b = 34 at eqn
    subst b
    exact .inr (.trap (k := 34) _ rfl rfl)
  · change b = 36 at eqn
    subst b
    exact .inr (.trap (k := 36) _ rfl rfl)
  · change b = 64 at eqn
    subst b
    exact .inr (.trap (k := 64) _ rfl rfl)
  · change b = 66 at eqn
    subst b
    exact .inr (.trap (k := 66) _ rfl rfl)
  · change b = 68 at eqn
    subst b
    exact .inr (.trap (k := 68) _ rfl rfl)
  · change b = 73 at eqn
    subst b
    exact .inr (.trap (k := 73) _ rfl rfl)

/-- The linked `__libc_realloc` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__libc_realloc" := by
  chat_register_symbol "__libc_realloc" Fn.__libc_realloc.fn place___libc_realloc Fn.__libc_realloc.instrs_from0 Fn.__libc_realloc.blocks_past Fn.__libc_realloc.instrs_b0
    Tables.LibcRealloc.checked, Locality.LibcRealloc.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.LibcRealloc
