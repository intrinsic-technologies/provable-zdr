import ProvableZdr.Gate.Proof.Machine.KernelFrame.Ownership
import ProvableZdr.Gate.Proof.Machine.ProcessExitNotify

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs Fields.File7

/-- Publication of a child leader's status, with optional immediate reaping. -/
def ExitNotify (k u : KernelData) (tid : Tid) (task : Task) : Prop :=
  ∃ v status reported, Grows k v ∧
    let retired := VM.retireExitTask v tid task.process
    let marked := retired.modifyProcess tid.toProcessId fun p =>
      {p with groupExit := some status, leaderExitStatus := some reported}
    Procs.Retirement v retired tid ∧ (u = marked ∨ u = marked.reapProcess tid.toProcessId)

theorem exit_notify_result {s : KernelState} {answers r tid task work}
    (mi : MachineInv s) (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work) (stage : work.stage = .notify)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r) :
    r.outcome = .exits ∧ ExitNotify s.external r.kernel tid task := by
  obtain ⟨child, facts⟩ := mi.procs
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨p, hit, _, alive, _⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (hit.symm.trans found)
    simp [Task.exitWork, phase] at alive
  obtain ⟨last, body, eq⟩ := Walk.runOutcome_ok ran
  rw [eq]
  unfold Syscalls.advanceExit at body
  apply stack_retries (Q := fun out u => out = .exits ∧ ExitNotify s.external u tid task) _ body
  intro ctx last out growth accepted
  let Good (k : KernelData) := Procs.Facts k child ∧ Pid1ProcessFacts k ∧ Cleanup.Pid1SignalsQuiet k ∧ Files.defaultActions k
  have g := growth.induct_state (A := Good) ⟨facts, mi.pid1.pid1Process, mi.pid1.pid1Quiet, mi.defaultActions⟩ (by
    rintro k id start n region _ ⟨f, init, quiet, actions⟩
    refine ⟨f.grow .., ?_⟩
    unfold StackGrowth.grow
    split <;> exact ⟨⟨init.rootNamespace, init.reaper, init.task, init.group⟩, ⟨quiet.task, quiet.group⟩, actions⟩)
  have here : ctx.kernel.task? tid = some task := by simpa only [KernelData.task?, growth.quiet.tasks] using found
  obtain ⟨exits, status, reported, events, retired, finished⟩ :=
    Procs.exit_notify_exact g.1 off (growth.quiet.current.trans current) here stage accepted
  exact ⟨exits, _, status, reported, growth, retired,
    retired.finish_choices g.1 g.2.1 g.2.2.1 g.2.2.2 off finished⟩

theorem retire_storage (k : KernelData) (tid : Tid) (pid : ProcessId) :
    let v := VM.retireExitTask k tid pid
    v.spaces = k.spaces ∧ v.backing = k.backing ∧ v.hostFacts = k.hostFacts := by
  unfold VM.retireExitTask KernelData.rememberLeader KernelData.retireSignalTarget
  repeat' first | exact ⟨rfl, rfl, rfl⟩ | split | dsimp only [Id.run]

theorem ExitNotify.storage {k u tid task} (notify : ExitNotify k u tid task) (off : tid ≠ pid1) :
    ∃ v, Grows k v ∧ u.spaces = v.spaces ∧ u.backing = v.backing ∧ Files.writerLimits u = Files.writerLimits k := by
  obtain ⟨v, st, reported, growth, retired, shape⟩ := notify
  have diff : tid.toProcessId ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid eq)
  let marked := (VM.retireExitTask v tid task.process).modifyProcess tid.toProcessId fun p =>
    {p with groupExit := some st, leaderExitStatus := some reported}
  have row : marked.process? .namespaceInit = v.process? .namespaceInit := by
    rw [Procs.process?_modifyProcess, ite_eq_right diff, retired.other _ diff]
  have reap : (marked.reapProcess tid.toProcessId).process? .namespaceInit = v.process? .namespaceInit := by
    rw [← row]
    simp only [KernelData.reapProcess, KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
    split <;> first | rfl | exact (diff (pid_of_compare (by assumption))).elim
  obtain ⟨spaces, backing, host⟩ := retire_storage v tid task.process
  refine ⟨v, growth, ?_⟩
  rcases shape with rfl | rfl <;> refine ⟨spaces, backing, ?_⟩
  all_goals
    unfold Files.writerLimits
    apply Prod.ext
    · exact congrArg (·.fileIdentitiesMapped) (host.trans growth.quiet.host)
    · first | rw [row] | rw [reap]
      simp only [KernelData.process?, growth.quiet.processes]

end ProvableZdr.Gate.Proof.KernelFrame
