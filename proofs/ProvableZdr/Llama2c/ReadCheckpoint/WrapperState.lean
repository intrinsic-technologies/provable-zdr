import ProvableZdr.Llama2c.ReadCheckpoint.ReopenDescriptor

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM

/-- Changing the current task's phase and wrapper backing retains its call
    readiness and process. -/
theorem keptMachine {a b : KernelData} {tid writes}
    (fr : Musl.CallsKeptApart a b tid id writes) (cur : a.current = some tid)
    (quiet : NoArmedTimer a) (ready : Musl.CallsReady a) :
    Musl.CallsReady b ∧ b.currentProcess? = a.currentProcess? := by
  obtain ⟨task,ph,found,eq⟩ := keptQuiet fr quiet
  let mid := a.setTask tid {task with phase := ph}
  have old : a.currentTask? = some task := by simp [KernelData.currentTask?,cur,found]
  have now : mid.currentTask? = some {task with phase := ph} := by
    simp [mid,KernelData.currentTask?,cur,task?_setTask]
  rw [eq]
  refine ⟨⟨?_,⟨ready.kvm.files,ready.kvm.vms⟩,?_⟩,?_⟩
  · exact (ready.quiet.updateTask found rfl (·.withPhase ph) : CurrentQuiet mid).of_tasks rfl rfl
  · intro u pc h
    apply ready.noHandler u pc
    apply (HandlerAt.congr (k₀:=a) (k:={mid with backing:=b.backing}) ?_ rfl).mp h
    change (mid.task? u).map Task.process=(a.task? u).map Task.process
    by_cases same : u=tid
    · subst u; simp [mid,task?_setTask,found]
    · simp [mid,task?_setTask,Ne.symm same]
  · change mid.currentProcess? = a.currentProcess?
    rw [KernelData.currentProcess?,now,KernelData.currentProcess?,old]; rfl

end ProvableZdr.Llama2c.ReadCheckpoint
