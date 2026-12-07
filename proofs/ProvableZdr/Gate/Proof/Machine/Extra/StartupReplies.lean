import ProvableZdr.Gate.Proof.Machine.Extra.BlockPause
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe
import ProvableZdr.Gate.Proof.Machine.Extra.StartupStep

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Recording the TID pointer and setting the FS base reject surplus answers.
An out-of-range FS base completes with EPERM. -/
theorem startup_reply_stop {k : KernelData} {tid answers stop cpu}
    (call : KernelData.PendingSyscall k tid) (noKvm : VM.NoKvm k)
    (kind : StartupControl call.entry)
    (stopped : Syscalls.execute k (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers cpu = .error stop) : Boot.QuietStop stop := by
  obtain ⟨selected,found,phase⟩ := pendingSyscall_lookup call
  rcases kind with nr | ⟨nr,option⟩
  · rw [nr,VM.setTidAddress_exact k tid call.task _ answers selected found noKvm] at stopped
    split at stopped <;> cases stopped
    exact .input _
  · rw [nr] at stopped
    by_cases low : (Engine.syscallArguments call.entry.context).arg2.toNat < Memory.Range.taskSize
    · rw [VM.archPrctl_setFS_exact k tid call.task call.entry _ answers selected found phase option low noKvm] at stopped
      split at stopped <;> cases stopped
      exact .input _
    · have present : k.currentTask?.isSome = true := by simp [KernelData.currentTask?,selected,found]
      rw [VM.archPrctl_setFS_eperm_exact k _ answers option (Nat.le_of_not_gt low) noKvm present] at stopped
      split at stopped <;> cases stopped
      exact .input _

private theorem direct_return {k : KernelData} {tid task entry value events}
    (selected : k.current = some tid) (found : k.task? tid = some task) (phase : task.phase = .syscall entry)
    (normal : Errno.restartCode? value = none) (quiet : task.signalPending = false) (clear : task.rseqNotify = false) :
    replySafe.Direct tid ⟨.returns value,k,events⟩ := by
  obtain ⟨call,pending,same,_⟩ := pendingSyscall?_of selected found phase
  exact ⟨normal,call,pending,same ▸ quiet,same ▸ clear⟩

/-- Neither startup operation changes whether a pending caller needs signal
delivery or rseq refresh. The updated pending row still carries its syscall. -/
theorem startup_reply_direct {k : KernelData} {tid answers r cpu}
    (call : KernelData.PendingSyscall k tid) (noKvm : VM.NoKvm k) (kind : StartupControl call.entry)
    (valid : k.tasksValid = true)
    (quiet : call.task.signalPending = false) (clear : call.task.rseqNotify = false)
    (ran : Syscalls.execute k (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers cpu = .ok r) : replySafe.Direct tid r := by
  obtain ⟨selected,found,phase⟩ := pendingSyscall_lookup call
  rcases kind with nr | ⟨nr,option⟩
  · rw [nr,VM.setTidAddress_exact k tid call.task _ answers selected found noKvm] at ran
    split at ran <;> cases ran
    let updated := {call.task with clearChildTid := (Engine.syscallArguments call.entry.context).arg1}
    exact direct_return (k := k.setTask tid updated) (task := updated) (entry := call.entry)
      selected (by simp [task?_setTask]) phase (tid_return_ordinary valid found) quiet clear
  · rw [nr] at ran
    by_cases low : (Engine.syscallArguments call.entry.context).arg2.toNat < Memory.Range.taskSize
    · rw [VM.archPrctl_setFS_exact k tid call.task call.entry _ answers selected found phase option low noKvm] at ran
      split at ran <;> cases ran
      let updated := {call.task with phase := .syscall (VM.withFS call.entry
        (Engine.syscallArguments call.entry.context).arg2)}
      exact direct_return (k := k.setTask tid updated) (task := updated) (value := 0)
        selected (by simp [task?_setTask]) rfl (by decide) quiet clear
    · have present : k.currentTask?.isSome = true := by simp [KernelData.currentTask?,selected,found]
      rw [VM.archPrctl_setFS_eperm_exact k _ answers option (Nat.le_of_not_gt low) noKvm present] at ran
      split at ran <;> cases ran
      exact direct_return selected found phase (by decide) quiet clear

end ProvableZdr.Gate.Proof.Extra.KernelStop
