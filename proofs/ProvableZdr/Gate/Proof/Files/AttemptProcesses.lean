import ProvableZdr.Gate.Proof.Files.GeneratedFrame
import LinuxUserProofs.Step.Growth

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The parts of the kernel that select a default trap action and decide
whether a fatal signal is allowed to terminate the addressed process. -/
private def processesAt (k : KernelData) :=
  (k.hostFacts.nestedPidNamespace,k.processes,fun tid => (k.task? tid).map Task.process)

private theorem phase_processes (k : KernelData) (tid phase) :
    processesAt (k.modifyTask tid (fun t => {t with phase})) = processesAt k := by
  unfold processesAt
  apply congrArg (fun x => (k.hostFacts.nestedPidNamespace,k.processes,x))
  funext other
  change ((k.modifyTask tid _).task? other).map _ = _
  rw [task?_modifyTask]
  split
  · subst tid; cases k.task? other <;> rfl
  · rfl

private theorem generated_processes {k u} (frame : GeneratedExternal k u) : processesAt u = processesAt k := by
  obtain ⟨back,change⟩ := frame.changes
  rcases change with rfl | ⟨tid,t,trap,_,found,_,rfl⟩
  · rfl
  · unfold processesAt
    apply congrArg (fun x => (k.hostFacts.nestedPidNamespace,k.processes,x))
    funext other
    change ((({k with backing := back} : KernelData).setTask tid _).task? other).map _ = _
    rw [task?_setTask]
    split
    · subst other
      change k.task? tid = some t at found
      rw [found]; rfl
    · rfl

private theorem cow_processes {k u : KernelData} {tid trap}
    (ran : Attempt.repairWrite? k tid trap = some u) : processesAt u = processesAt k := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
  obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := ran
  rw [phase_processes]
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
  rfl

private theorem stack_processes {k u : KernelData} {tid trap fails}
    (ran : Attempt.growStack? k tid trap fails = some u) : processesAt u = processesAt k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some ran
  rw [phase_processes]
  unfold StackGrowth.grow
  split <;> rfl

/-- A trap state observes the same process signal actions and root namespace
as the source of the instruction, including after all page-fault retries. -/
theorem attempt_processes (platform : GeneratedPlatformFrame) {s u : KernelState} {tid}
    (i : StepInputs) (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u) :
    u.external.hostFacts.nestedPidNamespace = s.external.hostFacts.nestedPidNamespace ∧
      u.external.processes = s.external.processes ∧
      ∀ t, (u.external.task? t).map Task.process = (s.external.task? t).map Task.process := by
  have same := attempt_relation (fun k v => processesAt v = processesAt k) (fun h h' => h'.trans h)
    (fun s u tsc fault step => generated_processes (platform s u tsc fault step))
    cow_processes stack_processes i task ran
  exact ⟨congrArg Prod.fst same,congrArg (fun p => p.2.1) same,fun t => congrArg (fun p => p.2.2 t) same⟩

end ProvableZdr.Gate.Proof.Files
