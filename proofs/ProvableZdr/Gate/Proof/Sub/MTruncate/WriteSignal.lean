import ProvableZdr.Gate.Proof.Files.ModelWriteKernel
import ProvableZdr.Gate.Proof.Files.SignalActions

namespace ProvableZdr.Gate.Proof.Files.ModelWrite
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- `Cleanup.pid1_prepare_write_signal` for SIGXFSZ under either disposition a
reached process can hold: the default one is dropped at an unkillable init, and
an ignored one is dropped everywhere. -/
private theorem prepare_dropped (s : Syscalls.Context) (t : Task) (p : Process)
    (task : s.kernel.currentTask? = some t) (process : s.kernel.currentProcess? = some p)
    (pid : t.process = .namespaceInit) (init : s.kernel.unkillable .namespaceInit = true)
    (act : (p.action Signal.SIGXFSZ).handler = Signal.SIG_DFL ∨
      (p.action Signal.SIGXFSZ).handler = Signal.SIG_IGN)
    (mask : t.blockedSignals = 0) :
    SendSignal.prepare pid1 t Signal.SIGXFSZ Signal.SI_USER s = .ok (.dropped 0, s) := by
  have ordinary : (Signal.defaultAction Signal.SIGXFSZ == .stop || Signal.SIGXFSZ == Signal.SIGCONT) = false := by
    decide
  have stop : (Signal.SIGXFSZ != Signal.SIGSTOP) = true := by decide
  have block : Signal.member t.blockedSignals Signal.SIGXFSZ = false := by rw [mask]; decide
  have unblockable : Signal.unblockable Signal.SIGXFSZ = false := by decide
  have kill : (Signal.SIGXFSZ == Signal.SIGKILL) = false := by decide
  have distinct : (Signal.SIG_IGN == Signal.SIG_DFL) = false := by decide
  rcases act with dfl | ign
  · cases exiting : t.exitWork.isSome <;>
      simp [SendSignal.prepare, getCurrentTask, getProcess, task, process, exiting,
        SendSignal.discardInitStop, stop, SendSignal.action, ordinary, unblockable, dfl, pid, block,
        SendSignal.ignored, init, get, getThe, MonadStateOf.get, StateT.get,
        bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
  · cases exiting : t.exitWork.isSome <;>
      simp [SendSignal.prepare, getCurrentTask, getProcess, task, process, exiting,
        SendSignal.discardInitStop, stop, SendSignal.action, ordinary, unblockable, ign, pid, block,
        SendSignal.ignored, init, kill, distinct, Signal.Action.ignores, get, getThe, MonadStateOf.get,
        StateT.get, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]

/-- A file-size refusal sends SIGXFSZ to the caller. PID 1 drops it at
preparation in every state with the entry state's signal view. -/
theorem size_signal_dropped {k : KernelData} (process : Pid1ProcessFacts k)
    (quiet : Cleanup.Pid1SignalsQuiet k) (active : k.current = some pid1) (actions : defaultActions k)
    (ctx : Context) (same : writeSignalView ctx.kernel = writeSignalView k) :
    SendSignal.sendFileSizeSignal ctx = .ok ((),ctx) := by
  have tasks : ctx.kernel.tasks = k.tasks := congrArg Prod.fst same
  have procs : ctx.kernel.processes = k.processes := congrArg (fun v => v.2.1) same
  have current : ctx.kernel.current = k.current := congrArg (fun v => v.2.2.1) same
  have root := congrArg (fun v => v.2.2.2.1) same
  have reaper := congrArg (fun v => v.2.2.2.2) same
  have here := process.of_tables root reaper tasks procs
  have calm := quiet.of_tables tasks procs
  have selected : ctx.kernel.current = some pid1 := current.trans active
  obtain ⟨t,found,group,_,_⟩ := here.task
  obtain ⟨p,existsGroup,_,_,_⟩ := here.group
  have task : ctx.kernel.currentTask? = some t := by simp [KernelData.currentTask?,selected,found]
  have proc : ctx.kernel.currentProcess? = some p := by
    rw [KernelData.currentProcess?, task]
    change ctx.kernel.process? t.process = some p
    rwa [group]
  have source : k.process? .namespaceInit = some p := by
    change k.processes[ProcessId.namespaceInit]? = some p
    rw [← procs]
    exact existsGroup
  have dropped := prepare_dropped ctx t p task proc group here.unkillable
    (actions _ p source Signal.SIGXFSZ) (calm.task t found).2.2
  simp [SendSignal.sendFileSizeSignal, getCurrent, getCurrentTask, selected, task, dropped,
    get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    Except.bind, pure, StateT.pure, Except.pure]

end ProvableZdr.Gate.Proof.Files.ModelWrite
