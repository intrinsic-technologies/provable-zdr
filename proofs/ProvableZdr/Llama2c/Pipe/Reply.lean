import ProvableZdr.Llama2c.Pipe.Launch

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition

/-- A returning pipe call preserves the visible-completion invariant for every task.
Input copies can update the address space and backing. Only the task table and current
selection have to survive the handler for this step. -/
theorem reply_returns {s : KernelState} {tid : Tid} {task : Task} {entry : SyscallEntry}
    {answers : List Syscalls.Answer} {k : KernelData} {value : BitVec 64} {events : List Event}
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .syscall entry) (quiet : Quiet s.external)
    (before : NoHiddenCompletions s)
    (returns : Syscalls.execute s.external (entry.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments entry.context) answers profileCpu = .ok ⟨.returns value, k, events⟩)
    (restart : Syscalls.Errno.restartCode? value = none)
    (running : k.current = s.external.current) (tasks : k.tasks = s.external.tasks) :
    ∃ t, LinuxUser.Engine.step P s (.reply answers) = .next t events ∧
      NoHiddenCompletions t ∧ Advance s := by
  have same (id : Tid) : k.task? id = s.external.task? id := by simp [KernelData.task?, tasks]
  have q := quiet tid task found
  have step := engine_reply_returns s tid task task entry entry answers _ value current found
    phase q.filters returns rfl restart (running.trans current) ((same tid).trans found)
    phase q.signals q.notify (quiet.noRseq.of_tasks tasks).areasKept
  refine ⟨_, step, ?_, advance_of_reply step⟩
  intro id u h
  change (k.setTask tid {task with phase := .user}).task? id = some u at h
  rw [task?_setTask] at h
  split at h
  · cases h; exact ⟨q.filters, by simp, by simp⟩
  · exact before _ _ ((same id).symm.trans h)

/-- The register part of the whitelist at the four standard pipe syscall entries. -/
theorem callOk {tid : Tid} {s : KernelState} {c : Ladder.Syscall} (caller : c.tid = tid)
    (shape : (c.number = SYS_read ∧ c.arguments.arg1 = 0) ∨
      (c.number = SYS_readv ∧ c.arguments.arg1 = 0 ∧ c.arguments.arg3 = 2) ∨
      (c.number = SYS_write ∧ (c.arguments.arg1 = 1 ∨ c.arguments.arg1 = 2)) ∨
      (c.number = SYS_writev ∧ (c.arguments.arg1 = 1 ∨ c.arguments.arg1 = 2) ∧
        c.arguments.arg3.toNat ≤ 2)) : CallOk tid s c := by
  rcases shape with ⟨nr, fd⟩ | ⟨nr, fd, n⟩ | ⟨nr, fd | fd⟩ | ⟨nr, fd | fd, n⟩ <;>
    simp_all [CallOk, argsOk, fdIn, SYS_read, SYS_write, SYS_open, SYS_close, SYS_lseek,
      SYS_mmap, SYS_mprotect, SYS_munmap, SYS_brk, SYS_ioctl, SYS_readv, SYS_writev]

end ProvableZdr.Llama2c.Pipe
