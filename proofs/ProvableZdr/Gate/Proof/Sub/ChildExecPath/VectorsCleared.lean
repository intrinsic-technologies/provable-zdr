import ProvableZdr.Gate.Proof.Sub.ChildExecPath.InputRead
import ProvableZdr.Gate.LinuxLemmas.Execve

/-! # The native vectors after `execve` clears the RLIMIT_NPROC flag

lean-x86's `execve` may copy the argument and environment strings at the kernel whose
caller row has its RLIMIT_NPROC flag cleared (`ExecRead.Holds.opening`'s second case,
`LinuxLemmas.Execve.limitCleared`). The flag is a credential: the caller's address space and process,
the backing pages and every access check stay as they were, so the native vectors still read. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

variable {k : KernelData} {tid : Tid} {t : Task}

private theorem cleared_current (cur : k.current = some tid) :
    (k.setTask tid (LinuxLemmas.Execve.limitCleared t)).currentTask? = some (LinuxLemmas.Execve.limitCleared t) := by
  simp only [KernelData.currentTask?]
  change k.current.bind _ = _
  rw [cur, Option.bind_some, task?_setTask, if_pos rfl]

private theorem cleared_space (cur : k.current = some tid) (row : k.task? tid = some t) :
    (k.setTask tid (LinuxLemmas.Execve.limitCleared t)).currentSpace? = k.currentSpace? := by
  have old : k.currentTask? = some t := by
    simp only [KernelData.currentTask?, cur, Option.bind_some, row]
  simp only [KernelData.currentSpace?, cleared_current cur, old, Option.bind_some,
    LinuxLemmas.Execve.limitCleared_space]
  rfl

theorem KernelBuffer.cleared {sp a bs} (cur : k.current = some tid) (row : k.task? tid = some t)
    (b : KernelBuffer k sp a bs) : KernelBuffer (k.setTask tid (LinuxLemmas.Execve.limitCleared t)) sp a bs :=
  ⟨(cleared_space cur row).trans b.space, b.bound, b.full, b.byte⟩

/-- The access checks read the caller's space and process limits, which the flag leaves alone. -/
theorem accessOk_cleared {access a n} (cur : k.current = some tid) (row : k.task? tid = some t)
    (ok : VM.AccessOk k access a n) :
    VM.AccessOk (k.setTask tid (LinuxLemmas.Execve.limitCleared t)) access a n := by
  intro task found
  rw [cleared_current cur] at found
  cases found
  exact ok t (by simp only [KernelData.currentTask?, cur, Option.bind_some, row])

theorem NativeVectors.cleared {sp} (cur : k.current = some tid) (row : k.task? tid = some t)
    (v : NativeVectors k sp) : NativeVectors (k.setTask tid (LinuxLemmas.Execve.limitCleared t)) sp :=
  ⟨fun j => ⟨(v.pointer j).buffer.cleared cur row, (v.pointer j).decode⟩,
    ⟨v.empty.buffer.cleared cur row, v.empty.decode⟩,
    fun j => ⟨(v.string j).buffer.cleared cur row, (v.string j).nonzero, (v.string j).short,
      accessOk_cleared cur row (v.string j).word⟩,
    ⟨v.path.buffer.cleared cur row, v.path.nonzero, v.path.short, accessOk_cleared cur row v.path.word⟩⟩

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
