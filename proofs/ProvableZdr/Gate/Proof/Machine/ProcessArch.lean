import ProvableZdr.Gate.Proof.Machine.ProcessHandlers
import LinuxUserProofs.VM.ArchPrctl

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- The engine is the only caller of arch_prctl, and its measured call uses ARCH_SET_FS. -/
theorem arch_result {s : KernelState} {tid answers cpu r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 158)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers cpu = .ok r) :
    tid ≠ pid1 ∧
      (r = ⟨.returns Syscalls.Errno.EPERM.result, s.external, []⟩ ∨
       r = ⟨.returns 0, s.external.setTask tid {call.task with phase := .syscall (VM.withFS call.entry (Engine.syscallArguments call.entry.context).arg2)}, []⟩) := by
  let raw := Engine.syscallArguments call.entry.context
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  have engine : childExecutable s tid = some 4 := by
    refine Classical.byContradiction (fun gate => ?_)
    have listed := (mi.childCalls.gate.pending tid child call gate).allowed
    rw [number] at listed
    exact absurd listed (by decide)
  have args := (mi.childCalls.engine.pending tid child call engine).1.args
  rw [number] at args
  change (raw.arg1 == Llama2c.ARCH_SET_FS) = true at args
  have option : raw.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS :=
    congrArg (BitVec.setWidth 32) (eq_of_beq args)
  have ran : Syscalls.execute s.external ArchPrctl.number raw answers cpu = .ok r := by
    rw [number] at ran
    exact ran
  refine ⟨child, ?_⟩
  by_cases bound : raw.arg2.toNat < Syscalls.Memory.Range.taskSize
  · rcases VM.archPrctl_setFS_every (cpu := cpu) _ _ _ _ raw answers current found phase option bound mi.pid1.noKvm
      with ⟨_, refused⟩ | ok
    · rw [refused] at ran; contradiction
    · exact .inr (Except.ok.inj (ran.symm.trans ok))
  · have present : s.external.currentTask?.isSome = true := by simp [KernelData.currentTask?, current, found]
    rw [VM.archPrctl_setFS_eperm_exact _ raw answers option (Nat.le_of_not_gt bound) mi.pid1.noKvm present] at ran
    split at ran <;> cases ran
    exact .inl rfl

/-- Replacing the saved context of a non-init caller leaves PID 1's fork entry intact. -/
private theorem rebase {k : KernelData} {tid task entry child} (old : Facts k child)
    (other : tid ≠ pid1) (found : k.task? tid = some task) (phase : task.phase = .syscall entry)
    (next : SyscallEntry) : Facts (k.setTask tid {task with phase := .syscall next}) child := by
  let new := {task with phase := Task.Phase.syscall next}
  have lookup (key : Tid) : (k.tasks.insert tid new).get? key =
      if tid = key then some new else k.task? key := task?_setTask k tid key new
  apply old.of_rows (k.tasks.insert tid new)
  · intro key
    rw [lookup]
    split
    · subst key; simp only [found, Option.map_some, new, rowView, phase, phaseKind]
    · rfl
  · intro e
    rw [lookup, ite_eq_right other]
    exact id

theorem arch_completed {s u : KernelState} {tid answers r es child} (mi : MachineInv s)
    (old : Facts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 158)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  have h := HandlerState.of_machine mi old
  obtain ⟨other, rfl | rfl⟩ := arch_result mi call number ran
  · exact complete_returning old h.empty h.ready rfl done_
  · obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    apply complete_returning (rebase old other found phase _) h.empty _ rfl done_
    refine ⟨h.ready.root, ?_, h.ready.actions⟩
    rw [task?_setTask, ite_eq_right other]
    exact h.ready.init

end ProvableZdr.Gate.Proof.Procs
