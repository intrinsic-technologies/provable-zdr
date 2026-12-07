import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.SyscallRet
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.SyscallRet

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.SyscallRet
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__syscall_ret.ir place___syscall_ret).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__syscall_ret.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__syscall_ret.ir place___syscall_ret) b := by
  have inside : b < 4 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__syscall_ret.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__syscall_ret.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 4, (4,4) ∈ entryMap (Fn.__syscall_ret.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__syscall_ret` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "__syscall_ret" := by
  register_symbol "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.instrs_from0 Fn.__syscall_ret.blocks_past Fn.__syscall_ret.instrs_b0
    Tables.SyscallRet.checked, Locality.SyscallRet.blocks, entriesLive

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.SyscallRet
