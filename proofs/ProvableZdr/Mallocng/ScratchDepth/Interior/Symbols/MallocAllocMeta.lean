import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.MallocAllocMeta
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.MallocAllocMeta

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.MallocAllocMeta
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__malloc_alloc_meta.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) b := by
  have inside : b < 47 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__malloc_alloc_meta.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__malloc_alloc_meta.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 47, (4,4) ∈ entryMap (Fn.__malloc_alloc_meta.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__malloc_alloc_meta` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "__malloc_alloc_meta" := by
  register_symbol "__malloc_alloc_meta" Fn.__malloc_alloc_meta.fn place___malloc_alloc_meta Fn.__malloc_alloc_meta.instrs_from0 Fn.__malloc_alloc_meta.blocks_past Fn.__malloc_alloc_meta.instrs_b0
    Tables.MallocAllocMeta.checked, Locality.MallocAllocMeta.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.MallocAllocMeta
