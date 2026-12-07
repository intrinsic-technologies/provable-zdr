import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Mmap
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Mmap

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Mmap
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__mmap.ir place___mmap).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__mmap.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__mmap.ir place___mmap) b := by
  have inside : b < 16 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__mmap.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__mmap.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 16, (4,4) ∈ entryMap (Fn.__mmap.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__mmap` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "__mmap" := by
  register_symbol "__mmap" Fn.__mmap.fn place___mmap Fn.__mmap.instrs_from0 Fn.__mmap.blocks_past Fn.__mmap.instrs_b0
    Tables.Mmap.checked, Locality.Mmap.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Mmap
