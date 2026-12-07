import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.SyscallCp
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalOpen

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.SyscallCp
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__syscall_cp.ir place___syscall_cp).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__syscall_cp.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__syscall_cp.ir place___syscall_cp) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__syscall_cp.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__syscall_cp.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.__syscall_cp.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `__syscall_cp` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "__syscall_cp" := by
  file_register_symbol "__syscall_cp" Fn.__syscall_cp.fn place___syscall_cp Fn.__syscall_cp.instrs_from0,
    Fn.__syscall_cp.blocks_past Fn.__syscall_cp.instrs_b0
    Tables.SyscallCp.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__syscall_cp.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.SyscallCp
