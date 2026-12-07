import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.VmWait
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.VmWait

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.VmWait
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__vm_wait.ir place___vm_wait).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__vm_wait.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__vm_wait.ir place___vm_wait) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__vm_wait.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__vm_wait.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.__vm_wait.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__vm_wait` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "__vm_wait" := by
  register_symbol "__vm_wait" Fn.__vm_wait.fn place___vm_wait Fn.__vm_wait.instrs_from0 Fn.__vm_wait.blocks_past Fn.__vm_wait.instrs_b0
    Tables.VmWait.checked, Locality.VmWait.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.VmWait
