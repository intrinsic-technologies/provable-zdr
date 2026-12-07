import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.LibcMallocImpl
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.LibcMallocImpl

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.LibcMallocImpl
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__libc_malloc_impl.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__libc_malloc_impl.ir place___libc_malloc_impl) b := by
  have inside : b < 72 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__libc_malloc_impl.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__libc_malloc_impl.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 72, (4,4) ∈ entryMap (Fn.__libc_malloc_impl.live i.val) ∨ i.val = 59 ∨ i.val = 63 := by decide +kernel
  rcases finite ⟨b,inside⟩ with live | eqn | eqn
  · exact .inl live
  · change b = 59 at eqn
    subst b
    exact .inr (.trap (k := 59) _ rfl rfl)
  · change b = 63 at eqn
    subst b
    exact .inr (.trap (k := 63) _ rfl rfl)

/-- The linked `__libc_malloc_impl` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "__libc_malloc_impl" := by
  register_symbol "__libc_malloc_impl" Fn.__libc_malloc_impl.fn place___libc_malloc_impl Fn.__libc_malloc_impl.instrs_from0 Fn.__libc_malloc_impl.blocks_past Fn.__libc_malloc_impl.instrs_b0
    Tables.LibcMallocImpl.checked, Locality.LibcMallocImpl.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.LibcMallocImpl
