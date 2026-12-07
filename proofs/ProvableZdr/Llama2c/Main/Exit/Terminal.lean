import ProvableZdr.Llama2c.Main.Exit.Ready

namespace ProvableZdr.Llama2c.Main.Exit

open X86 LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition

/-- The tree, file data and device queues observed by the release at termination. -/
private def observed (k : KernelData) := (k.fileSystem, k.backing, k.pipes, k.ttys)

/-- The still-live task retains its address space and descriptor table until
publication of its exit event. -/
private def stagedData (k : KernelData) := (observed k, k.spaces, k.fileTables, k.openFiles)

private theorem startData {k : KernelData} {tid : Tid} {task : Task}
    {proc : LinuxUser.Process} {status : ExitStatus} {entry : SyscallEntry}
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false) :
    stagedData (startGroupExit k tid task proc status) = stagedData k := by
  have noRetarget (u : KernelData) : u.retargetSignals tid task (~~~task.blockedSignals) = u := by
    unfold KernelData.retargetSignals
    simp [quiet]
  simp only [startGroupExit, startGroupExitMembers, List.foldl_cons, List.foldl_nil,
      Syscalls.Exit.beginThread, Task.exitWork, phase, noRetarget, Option.isSome_none,
      Bool.false_eq_true, ite_false, Task.heldWait, Id.run, pure]
  split <;> rfl

private theorem exitObserved {k : KernelData} {tid : Tid} {task : Task}
    {proc : LinuxUser.Process} {status : ExitStatus} {entry : SyscallEntry}
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false) :
    observed (exitGroupKernel k tid task proc status) = observed k := by
  have start := congrArg Prod.fst (startData (k := k) (tid := tid) (proc := proc)
    (status := status) phase quiet)
  have retire (u : KernelData) (pid : ProcessId) : observed (retireExitTask u tid pid) = observed u := by
    have signal : observed (u.retireSignalTarget pid tid) = observed u := by
      unfold KernelData.retireSignalTarget
      split <;> rfl
    have leader (v : KernelData) : observed (v.rememberLeader pid) = observed v := by
      unfold KernelData.rememberLeader
      simp only [Id.run]
      split <;> rfl
    unfold retireExitTask
    split
    · exact (leader _).trans signal
    · exact signal
  rw [exitGroupKernel_staged]
  exact (retire {stagedKernel k tid task proc status (.stage .notify) with current := some tid}
    task.process).trans start

private theorem expiredObserved {k u : KernelData} (timers : TimersExpired k u) :
    observed u = observed k ∧ u.tasks = k.tasks := by
  induction timers with
  | refl => exact ⟨rfl, rfl⟩
  | expire _ _ _ _ _ ih => exact ih

/-- The synchronous exit and its timer suffix preserve file bytes, all tty
observations and the pipe output bound. The sole task has been retired. -/
theorem terminalSafe {l : Launch} {s final : KernelState} {task proc status entry}
    (old : Safe l.initial s l.tid l.ports) (only : OnlyTask s l.tid)
    (found : s.external.task? l.tid = some task) (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false)
    (timers : TimersExpired (exitGroupKernel s.external l.tid task proc status) final.external) :
    Safe l.initial final l.tid l.ports ∧ final.external.tasks.isEmpty = true := by
  obtain ⟨_, gone, _⟩ := exitGroupKernel_facts _ _ _ _ status entry found phase quiet (only.toList found)
  obtain ⟨frame, tasks⟩ := expiredObserved timers
  have finalFrame := frame.trans (exitObserved phase quiet)
  simp only [observed, Prod.mk.injEq] at finalFrame
  obtain ⟨fs, backing, pipes, ttys⟩ := finalFrame
  have absent (id : Tid) : final.external.task? id = none := by
    unfold KernelData.task?
    rw [tasks]
    exact gone id
  refine ⟨⟨?_, ⟨fs.trans old.files.1, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro id t present
    rw [absent] at present
    contradiction
  · intro pg hp off hi
    rw [backing]
    exact old.files.2 pg hp off hi
  · intro fd f desc
    simp [descriptorFile?, absent] at desc
  · intro t sp present _
    rw [absent] at present
    contradiction
  · intro id
    simpa only [ttyWritten, KernelData.tty?, ttys] using old.ttys id
  · simpa only [pipeBytes, KernelData.pipe?, pipes] using old.bounded
  · apply Std.TreeMap.isEmpty_iff_forall_contains.mpr
    intro id
    rw [Std.TreeMap.contains_eq_isSome_getElem?, ← Std.TreeMap.get?_eq_getElem?,
      show final.external.tasks.get? id = none from absent id]
    rfl

/-- In a yielded exit_group, every pre-publication cleanup stage preserves
the frozen observations, including the reached sink and fd table. -/
theorem stagedSafe {l : Launch} {s : KernelState} {task proc status stage}
    {x : LinuxUserProofs.VM.State Img.image}
    (old : Safe l.initial s l.tid l.ports)
    (h : StagedFrom x s.external l.tid task proc status stage) :
    Safe l.initial x.machine l.tid l.ports := by
  obtain ⟨entry, phase⟩ := h.pending
  have start := startData (k := s.external) (tid := l.tid) (proc := proc) (status := status) phase h.quiet
  have data : stagedData (stagedKernel s.external l.tid task proc status stage) =
      stagedData s.external := by
    rcases stage with _ | (_ | _ | _) <;> exact start
  have frame : stagedData x.machine.external = stagedData s.external := by
    rcases h.kernel with eq | eq <;> rw [eq] <;> exact data
  simp only [stagedData, observed, Prod.mk.injEq] at frame
  obtain ⟨⟨fs, backing, pipes, ttys⟩, spaces, tables, files⟩ := frame
  have current := stagedKernel_task (proc := proc) (status := status) h.found phase h.quiet stage
  have selected : x.machine.external.task? l.tid =
      some {task with phase := .exiting (stagedWork proc status stage), pendingSignals := [], rseq := none, rseqNotify := false} := by
    rcases h.kernel with eq | eq <;> rw [eq] <;> exact current
  refine ⟨?_, ⟨fs.trans old.files.1, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro id t found
    by_cases same : id = l.tid
    · subst id
      obtain rfl := Option.some.inj (found.symm.trans selected)
      refine ⟨(old.completions _ _ h.found).1, ?_, ?_⟩ <;> intro _ _ bad <;> cases bad
    · rw [h.staged.kernel.gone same] at found
      contradiction
  · intro pg hp off hi
    rw [backing]
    exact old.files.2 pg hp off hi
  · intro fd f desc
    apply old.opened fd f
    simpa only [descriptorFile?, selected, h.found, KernelData.fileTable?, tables, files,
      Option.bind_eq_bind, Option.bind_some] using desc
  · intro t sp found space
    obtain rfl := Option.some.inj (found.symm.trans selected)
    apply old.mapped task sp h.found
    simpa only [KernelData.space?, spaces] using space
  · intro id
    simpa only [ttyWritten, KernelData.tty?, ttys] using old.ttys id
  · simpa only [pipeBytes, KernelData.pipe?, pipes] using old.bounded

/-- The model's actual process exit names the task group installed at launch. -/
theorem terminalEventOfOutcome {l : Launch} {s : KernelState} {task : Task}
    (found : s.external.task? l.tid = some task)
    {status : ExitStatus} (ok : Spec.Llama2c.Outcome status)
    (launchTaskProcess : ∀ t, s.external.task? l.tid = some t → t.process = l.tid.toProcessId) :
    ExitedAmong l.initial l.tid [.exit task.process status] := by
  obtain ⟨program, choice, _, _, loaded⟩ := l.ok.loaded
  obtain ⟨interpreter, built⟩ := load_eq_build program input l.launch choice l.tid loaded
  obtain ⟨first, selected, _, _, group_, _⟩ := build_task program input l.launch choice l.tid interpreter
  rw [← built] at selected
  refine ⟨first, status, [], selected, ok, by simp, ?_⟩
  simp only [List.nil_append, launchTaskProcess task found, group_]

theorem terminalEvent {l : Launch} {s : KernelState} {task : Task}
    (found : s.external.task? l.tid = some task)
    (launchTaskProcess : ∀ t, s.external.task? l.tid = some t → t.process = l.tid.toProcessId) :
    ExitedAmong l.initial l.tid [.exit task.process (.exited 0)] :=
  terminalEventOfOutcome found (.inl rfl) launchTaskProcess

/-- The process named by the machine's final event is the launched child,
also when stdout was flushed and timers fired on either side of the write.
The native call's stack stores keep the task table. -/
theorem ownerAfterFlush {l : Launch} {s : KernelState} {before start pending out returned user end_ : KernelData}
    (here : Here Concrete.carry l .exit s)
    (stores : before.tasks = s.external.tasks) (preTimers : TimersExpired before start)
    (enter : PhaseChanged start pending l.tid) (write : Pipe.PipeEffects pending out)
    (leave : PhaseChanged out returned l.tid) (postTimers : TimersExpired returned user)
    (last : PhaseChanged user end_ l.tid) :
    ∀ t, end_.task? l.tid = some t → t.process = l.tid.toProcessId := by
  let owner (k : KernelData) := ∀ t, k.task? l.tid = some t → t.process = l.tid.toProcessId
  have preserve {a b : KernelData} (tasks : b.tasks = a.tasks) (h : owner a) : owner b := by
    intro t hit
    apply h t
    simpa only [KernelData.task?, tasks] using hit
  have change {a b : KernelData} (phase : PhaseChanged a b l.tid) (h : owner a) : owner b := by
    obtain ⟨old, now, was, isNow, same, _⟩ := phase.task?
    intro t hit
    obtain rfl := Option.some.inj (hit.symm.trans isNow)
    exact same.trans (h old was)
  have atEntry : owner s.external := by
    obtain ⟨_, _, _, rfl, cut⟩ := here.2.1
    exact cut.kernel.taskProcess
  have active := change enter (preserve preTimers.memory.2.2.2 (preserve stores atEntry))
  have after := change leave (preserve write.tasks active)
  exact change last (preserve postTimers.memory.2.2.2 after)

end ProvableZdr.Llama2c.Main.Exit
