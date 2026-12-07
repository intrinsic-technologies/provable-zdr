import ProvableZdr.Llama2c.Pipe.Reply

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition

/-- Record the same returning syscall in the engine and in the frozen syscall trace.
The caller resumes with the handler's kernel data and its phase set to user. -/
theorem visible_return {s : KernelState} {tid : Tid} {task : Task} {e : SyscallEntry}
    {answers : List Syscalls.Answer} {k : KernelData} {v : BitVec 64}
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .syscall e) (quiet : Quiet s.external) (before : NoHiddenCompletions s)
    (exec : ∀ cpu, Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) answers cpu = .ok ⟨.returns v,k,[]⟩)
    (restart : Syscalls.Errno.restartCode? v = none)
    (running : k.current = s.external.current) (tasks : k.tasks = s.external.tasks) :
    let t := returned s e v (k.setTask tid {task with phase := .user})
    Engine.step P s (.reply answers) = .next t [] ∧ NoHiddenCompletions t ∧
      ∃ c, Ladder.completedSyscall P s answers = some c ∧ c.tid = tid ∧
        c.number = (e.context.get .rax &&& 0xffffffff).toNat ∧
        c.arguments = Engine.syscallArguments e.context ∧ c.result = some v.toInt := by
  intro t
  have same (id : Tid) : k.task? id = s.external.task? id := by simp [KernelData.task?, tasks]
  have q := quiet tid task found
  have step := engine_reply_returns s tid task task e e answers _ v current found phase q.filters
    (exec _) rfl restart (running.trans current) ((same tid).trans found) phase q.signals
    q.notify (quiet.noRseq.of_tasks tasks).areasKept
  refine ⟨step, ?_, ?_⟩
  · intro id u h
    change (k.setTask tid {task with phase := .user}).task? id = some u at h
    rw [task?_setTask] at h
    split at h
    · cases h; exact ⟨q.filters, by simp, by simp⟩
    · exact before _ _ ((same id).symm.trans h)
  · obtain ⟨call, pending, selected, saved⟩ := pendingSyscall?_of current found phase
    have complete : Engine.completeSyscall P s tid ⟨.returns v,k,[]⟩ = .next t [] := by
      change Engine.step P s (.reply answers) = .next t [] at step
      simpa only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, pending, Engine.replySyscall, Engine.seccompVerdict, selected, q.filters,
        saved, syscallNumber_eq, exec] using step
    have recorded := exec ({} : Syscalls.CpuInfo)
    simp only [Ladder.completedSyscall, current, found, phase, q.filters, Option.bind_eq_bind,
      Option.bind_some, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, recorded, complete, Option.pure_def]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

end ProvableZdr.Llama2c.Pipe
