import ProvableZdr.Gate.Proof.Machine.Extra.SendRetryTrace
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteRetryTrace
import ProvableZdr.Gate.Proof.Machine.Extra.RetryNormal
import ProvableZdr.Gate.Proof.Machine.ChildPipeRetry

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Lookup by VSOCK transfer direction, allowing the iterator's byte cursor to advance. -/
def transferFile? (sending : Bool) : Wait → Option OpenFileId
  | .socket (.vsock (.receive it)) => if sending then none else some it.file
  | .socket (.vsock (.send it)) => if sending then some it.file else none
  | _ => none

/-- When PID 1 reblocks on a measured retry, its first held reference and both transfer directions agree.
The global-init premises govern SIGPIPE on writes. The wait catalog comes from MachineInv. -/
theorem retryTrace_references {g m : KernelData} {t e old new saved wait}
    (global : g.hostFacts.nestedPidNamespace = .known false) (init : t.process = .namespaceInit)
    (gate : GateWait old) (trace : Resume.RetryTrace g m pid1 t e old)
    (found : m.task? pid1 = some new) (blocked : new.phase = .blocked saved wait) :
    old.references.head? = wait.references.head? ∧ ∀ sending, transferFile? sending old = transferFile? sending wait := by
  have reads {source file} (kind : ChildFds.PipeReadOf source file)
      (tr : Resume.RetryTrace g m pid1 t e source) :
      source.references.head? = wait.references.head? ∧ ∀ s, transferFile? s source = transferFile? s wait := by
    obtain ⟨_,form,_,_⟩ := ChildFds.retryTrace_pipe_read kind tr found blocked
    rcases kind with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rcases form with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> exact ⟨rfl,fun _ => rfl⟩
  have writes {source file} (kind : PipeWriteOn file source) (tr : Resume.RetryTrace g m pid1 t e source) :
      source.references.head? = wait.references.head? ∧ ∀ s, transferFile? s source = transferFile? s wait := by
    have form := retryTrace_pipe_write_file global init kind tr found blocked
    cases kind <;> cases form <;> exact ⟨rfl,fun _ => rfl⟩
  cases old <;> try exact False.elim gate
  case pipeRead => exact reads (.inl ⟨_,_,rfl⟩) trace
  case pipeReadv => exact reads (.inr ⟨_,_,rfl⟩) trace
  case pipeWrite => exact writes (.scalar ..) trace
  case pipeWritev => exact writes (.vector ..) trace
  case child => rw [retryTrace_child_wait trace found blocked]; exact ⟨rfl,fun _ => rfl⟩
  case pause => exact (retryTrace_pause_no_block trace found blocked).elim
  case sleep => exact (retryTrace_sleep_no_block trace found blocked).elim
  case socket socket =>
    cases socket <;> try exact False.elim gate
    rename_i v
    cases v with
    | connect file =>
      rw [retryTrace_connect_wait trace found blocked]; exact ⟨rfl,fun _ => rfl⟩
    | receive it =>
      rw [retryTrace_receive_file trace found blocked]; exact ⟨rfl,fun _ => rfl⟩
    | send it =>
      obtain ⟨next,rfl,file⟩ := retryTrace_send_file global init trace found blocked
      exact ⟨congrArg some file.symm,fun s => by cases s <;> simp [transferFile?,file]⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
