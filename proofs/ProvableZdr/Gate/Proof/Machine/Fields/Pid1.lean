import ProvableZdr.Gate.Proof.Files.WriteActionHandler
import ProvableZdr.Gate.Census.Progress
import LinuxUserProofs.Step.Growth.Kill
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.ProcessExec
import ProvableZdr.Gate.Proof.Machine.ProcessExitGroup
import ProvableZdr.Gate.Proof.Machine.ProcessConnect
import ProvableZdr.Gate.Proof.Machine.ProcessSeek
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.ProcessLimits
import ProvableZdr.Gate.Proof.Machine.ProcessRandom
import ProvableZdr.Gate.Proof.Machine.ProcessClock
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl
import ProvableZdr.Gate.Proof.Machine.ProcessRegularRead
import ProvableZdr.Gate.Proof.Machine.PrefixFromInv
import ProvableZdr.Gate.Proof.Machine.ProcessMappings
import ProvableZdr.Gate.Proof.Machine.ProcessInstall
import ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps
import ProvableZdr.Gate.Proof.Machine.ProcessExitStages
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan
import ProvableZdr.Gate.Proof.Machine.ProcessResume
import ProvableZdr.Gate.Proof.Machine.Pid1Init
import ProvableZdr.Gate.Proof.Machine.ForkRows
import ProvableZdr.Gate.Proof.Machine.ProcessArch
import ProvableZdr.Gate.Proof.Machine.ProcessKill
import ProvableZdr.Gate.Proof.Machine.ProcessWait
import ProvableZdr.Gate.Proof.Machine.ProcessMemory
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward

/-! # `Pid1Facts`: forward machine field for PID 1

The field records PID 1's quiet signals, process and settled task, and the absence of KVM
objects. The run proof excludes traps. The reply proof follows each handler and its return.
Transfer calls and their retries share the pipe, socket, and signal preservation proofs. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Fields
namespace Pid1

/-- `Pid1Facts` of a state is `InitFacts` of its kernel. -/
theorem init {s : KernelState} (facts : Pid1Facts s) : InitFacts s.external :=
  ⟨facts.pid1Quiet, facts.pid1Process, facts.noKvm, facts.settled⟩

theorem of_init {s : KernelState} (facts : InitFacts s.external) : Pid1Facts s :=
  ⟨facts.quiet, facts.process, facts.noKvm, facts.settled⟩

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : Pid1Facts s :=
  ⟨Cleanup.boot_pid1_signals_quiet loaded, (boot_pid1_process loaded).1, boot_noKvm loaded,
    boot_pid1_phase loaded⟩

/-- At a gate instruction the census supplies an event-free successor. In a crypto
body the live invocation supplies it, including the return to the caller. A trap
would either stop the engine or produce a trap event. -/
theorem pid1NoTrap {h s w inputs} (inv : Invariant installed h s w) (mi : MachineInv s) :
    ∀ (task : KernelData.UserExecution s.external Spec.Gate.pid1) trap after,
      Attempt.run P s task inputs ≠ .trap trap after := by
  intro task trap after trapped
  have active : Control.selected s := ⟨task.selected, by
    simpa [TaskAt.lookup task.toTaskAt] using task.user⟩
  have m := inv.endpoint.refined.machine
  have progress : ∃ u, Engine.step P s (.run inputs) = .next u [] := by
    rcases m.control active with gate | crypto
    · exact Census.Progress.gate m active gate inputs
    · letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
      obtain ⟨_, _, _, _, _, _, _, c, _, _, r, n, path, live⟩ := crypto
      have form := c.cert.covered live active.1
      cases path with
      | next step _ =>
        obtain ⟨u, ord, _⟩ := c.cert.advance live active.1 form step inputs
        exact ⟨u, ord.step⟩
      | last step =>
        obtain ⟨u, ord, _⟩ := c.cert.finish live active.1 form step inputs
        exact ⟨u, ord.step⟩
  obtain ⟨u, ran⟩ := progress
  obtain ⟨owner, found, _⟩ := m.user active
  obtain ⟨_, row, _⟩ := Procs.attempt_trap_phase inputs task trapped
  obtain ⟨ref, atRef, _⟩ := taskAt?_of_task? row
  rw [engineStep_trap task.selected found trapped atRef] at ran
  exact trapped_ne_next_nil P after ref trap inputs.failingFrameGrowths u ran

/-- A run decision: any task's instruction, its arrival at `SYSCALL`, or a child's unrepaired
trap (`InitSame.run`, `Machine/Pid1Init.lean`). PID 1's own trap is `pid1NoTrap`. -/
theorem step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Pid1Facts u := by
  obtain ⟨child, facts⟩ := mi.procs
  exact of_init (pid1Facts_run (init mi.pid1) mi.defaultActions facts.leaders (pid1NoTrap inv mi)
    step)

/-- The process invariant rules out a successful parent notification. -/
theorem replyNotify {h s w answers next es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (idle : s.external.current = none)
    (got : s.external.notifyParent answers = some (next, es)) : InitFacts next := by
  obtain ⟨_, facts⟩ := mi.procs
  simp [KernelData.notifyParent, facts.noNotification] at got

private theorem exitFactsOfRows {k u : KernelData} (old : InitFacts k)
    (task : u.task? pid1 = k.task? pid1) (group : u.process? .namespaceInit = k.process? .namespaceInit)
    (root : u.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace)
    (reaper : u.namespaceReaper = k.namespaceReaper) (noKvm : VM.NoKvm u) : InitFacts u :=
  ⟨⟨fun t hit => old.quiet.task t (task.symm.trans hit),
    fun p hit => old.quiet.group p (group.symm.trans hit)⟩,
   ⟨root.trans old.process.rootNamespace, reaper.trans old.process.reaper,
    task ▸ old.process.task, group ▸ old.process.group⟩,
   noKvm, fun t hit => old.settled t (task.symm.trans hit)⟩

namespace ResumeFacts

/-- A release keeps PID 1's rows, the namespace facts and the absence of KVM objects
(lean-x86: `releaseOpenFile` is `releasedFileResources`, then the socket's erase). -/
private theorem releaseFacts {k : KernelData} (h : InitFacts k) (fd : OpenFileId) :
    InitFacts (k.releaseOpenFile fd) := by
  have kept := KernelData.releaseOpenFile_kept h.noKvm fd
  have env : (k.releaseOpenFile fd).hostFacts = k.hostFacts ∧
      (k.releaseOpenFile fd).namespaceReaper = k.namespaceReaper := by
    have base : (VM.releasedFileResources k fd).hostFacts = k.hostFacts ∧
        (VM.releasedFileResources k fd).namespaceReaper = k.namespaceReaper := by
      simp only [VM.releasedFileResources, VM.releaseDriver_noKvm h.noKvm fd]
      unfold KernelData.dropUnopenedPipes; dsimp only
      repeat' split
      all_goals first
        | exact ⟨rfl, rfl⟩
        | simp [KernelData.notifyPipeReaders, KernelData.notifyPipeWriters, KernelData.notifyReady]
    rw [KernelData.releaseOpenFile_eq]
    split
    · exact ⟨rfl, rfl⟩
    · split <;> exact base
  exact exitFactsOfRows h (by simp only [KernelData.task?, kept.tasks])
    (by simp only [KernelData.process?, kept.processes]) (congrArg _ env.1) env.2 kept.noKvm

/-- The last reference can remove a description, notify epoll, or release a VSOCK socket. -/
private theorem releaseOne {k u : KernelData} {fd es} (h : InitFacts k) (_sockets : OnlyVsockSockets k)
    (ran : k.releaseOpenFileCheckedE fd = .ok (u, es)) : InitFacts u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ran
  exact releaseFacts h fd

end ResumeFacts

namespace Handler
open LinuxUser.Syscalls

private abbrev Rows (k : KernelData) := InitFacts k ∧ Procs.TaskLeaders k

private theorem initial {s : KernelState} (mi : MachineInv s) : Rows s.external := by
  obtain ⟨_, procs⟩ := mi.procs
  exact ⟨init mi.pid1, procs.leaders⟩

private theorem transport {k u : KernelData} (old : Rows k) (same : InitSame k u) : Rows u := by
  refine ⟨same.facts old.1, fun id new hit => ?_⟩
  have ids := same.procs id
  rw [hit, Option.map_some] at ids
  obtain ⟨t, row, eq⟩ := Option.map_eq_some_iff.mp ids.symm
  exact eq.symm.trans (old.2 id t row)

private theorem grow {k : KernelData} (old : Rows k) (id addr count perm kind) :
    Rows (StackGrowth.grow k id addr count perm kind) := by
  unfold StackGrowth.grow
  split <;> exact transport old InitSame.same

private theorem memory {k u : KernelData} (old : Rows k) (frame : Procs.MemoryFrame k u) : Rows u := by
  cases frame
  exact transport old InitSame.same

private theorem blocked {w ctx last out} (old : Rows ctx.kernel)
    (ran : (block w).run ctx = .ok (out,last)) : Rows last.kernel := by
  obtain ⟨_, _, _, entry, _, hit, _, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact transport old ((InitSame.refl _).setTask _ hit rfl (fun h => h.move (.blocked entry w) trivial))

/-- The return sweep leaves a kernel without KVM objects alone. -/
private theorem dispatch {k nr raw answers cpu r handler}
    (catalogued : catalog.lookup nr = some handler)
    (body : ∀ {out last}, (handler raw).run {kernel := k, answers, cpu} = .ok (out,last) →
      Rows last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Rows r.kernel := by
  unfold Syscalls.execute at ran
  rw [catalogued] at ran
  obtain ⟨last, whole, ker⟩ := Walk.runOutcome_ok ran
  rw [ker]
  unfold withDriverReleaseOnReturn at whole
  obtain ⟨out, mid, rawBody, tail⟩ := run_bind_ok whole
  have rows := body rawBody
  generalize eq : r.outcome = result at tail
  cases out <;> try (cases tail; exact rows)
  obtain ⟨task, c, got, rest⟩ := run_bind_ok (a := getCurrentTask) tail
  rw [(run_getCurrentTask got).1] at rest
  obtain ⟨_, c2, sweep, finish⟩ := run_bind_ok (a := Driver.releaseUnheld task.space) rest
  change Kvm.releaseUnheld task.space mid = .ok (_, _) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ rows.1.noKvm.allKvmReferenced] at sweep
  cases sweep
  cases finish
  exact rows

private theorem fork {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 57)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Rows r.kernel := by
  obtain ⟨frame, _⟩ := ForkRows.pending mi call nr ran
  have old := initial mi
  -- A fork settles PID 1's row (`forkSettled`, lean-x86), which keeps every field these facts read.
  have back : ∀ {t}, r.kernel.task? pid1 = some t → ∃ t0, s.external.task? pid1 = some t0 ∧
      forkSettled t = forkSettled t0 := fun hit => frame.pid1_of hit
  have fwd : ∀ {t0}, s.external.task? pid1 = some t0 → ∃ t, r.kernel.task? pid1 = some t ∧
      forkSettled t = forkSettled t0 := fun hit => frame.pid1_to hit
  have group := frame.initGroup
  generalize eq : r.kernel = k at frame back fwd group ⊢
  cases frame with
  | unchanged => exact old
  | allocated _ _ _ resources rows =>
    have process := old.1.process
    have quiet : ∀ t, k.task? pid1 = some t →
        t.pendingSignals = [] ∧ t.sharedSignalWake = false ∧ t.blockedSignals = 0 := by
      intro t hit
      obtain ⟨t0, was, settled⟩ := back hit
      obtain ⟨pending, wake, mask⟩ := old.1.quiet.task t0 was
      exact ⟨(congrArg Task.pendingSignals settled).trans pending,
        (congrArg Task.sharedSignalWake settled).trans wake,
        (congrArg Task.blockedSignals settled).trans mask⟩
    have calm : ∀ t, k.task? pid1 = some t → Pid1Settled t := by
      intro t hit
      obtain ⟨t0, was, settled⟩ := back hit
      have prior := old.1.settled t0 was
      have phase : t.phase = t0.phase := (congrArg Task.phase settled :)
      exact ⟨(congrArg Task.rseq settled).trans prior.rseq,
        (congrArg Task.rseqNotify settled).trans prior.notify, phase ▸ prior.phase⟩
    have taskFacts : ∃ t, k.task? pid1 = some t ∧ t.process = .namespaceInit ∧
        t.exitWork = none ∧ t.seccompFilters = [] := by
      obtain ⟨t0, found, proc, _, filters⟩ := process.task
      obtain ⟨t, now, settled⟩ := fwd found
      exact ⟨t, now, (congrArg Task.process settled).trans proc, (calm t now).idle,
        (congrArg Task.seccompFilters settled).trans filters⟩
    refine ⟨⟨⟨quiet, fun p hit => old.1.quiet.group p (group.symm.trans hit)⟩,
      ⟨rows.host ▸ process.rootNamespace, rows.reaper.trans process.reaper,
        taskFacts, group ▸ process.group⟩,
      Contracts.Attempt.noKvm_of_tables old.1.noKvm resources.2.1 resources.2.2,
      calm⟩, ?_⟩
    intro id new row
    rw [rows.task?_eq] at row
    split at row
    · rename_i same
      cases same
      cases row
      exact rows.leader
    · split at row
      · obtain ⟨y, was, rfl⟩ := Option.map_eq_some_iff.mp row
        exact old.2 id y was
      · exact old.2 id new row

private theorem arch {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 158)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Rows r.kernel := by
  obtain ⟨off, rfl | rfl⟩ := Procs.arch_result mi call nr ran
  · exact initial mi
  · exact transport (initial mi) (InitSame.setTask_other _ off _ (by
      rw [show s.external.task? tid = some call.task from Option.get_mem call.present]; rfl))

private theorem reap (k : KernelData) (pid : ProcessId) (off : pid ≠ .namespaceInit) :
    InitSame k (k.reapProcess pid) := by
  letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · simp only [KernelData.task?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_map, Option.map_map]
    cases k.tasks[pid1]? with
    | none => rfl
    | some t => simp only [Option.map_some, Function.comp_apply]; repeat' first | rfl | split
  · simp [KernelData.process?, KernelData.reapProcess, Std.TreeMap.getElem?_erase, off]
  · intro id
    simp only [KernelData.task?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_map, Option.map_map]
    cases k.tasks[id]? with
    | none => rfl
    | some t => simp only [Option.map_some, Function.comp_apply]; repeat' first | rfl | split
  · intro old new before after good
    simp only [KernelData.task?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_map] at before after
    rw [before, Option.map_some] at after
    cases after
    repeat' first | exact good | exact good.move _ trivial | split

/-- A successful wait4 scan can reap only a process with a published exit status. -/
private theorem waitScan {ctx last : Context} {target status usage out} (old : Rows ctx.kernel)
    (scan : Procs.WaitCall.Scan ctx target status usage out last) :
    Rows last.kernel ∧ last.kernel.sockets = ctx.kernel.sockets := by
  cases scan with
  | unchanged _ eq => rw [eq]; exact ⟨old, rfl⟩
  | parked b =>
    refine ⟨blocked old b, ?_⟩
    obtain ⟨_, _, _, _, _, _, _, eq⟩ := Contracts.Attempt.block_run_frame b
    rw [eq]
    rfl
  | reaped _ caller pid g total _ row _ dead mem =>
    have off : pid ≠ .namespaceInit := by
      rintro rfl
      obtain ⟨p, hit, alive, leader, _⟩ := old.1.process.group
      cases Option.some.inj (hit.symm.trans row)
      simp [Process.exitStatus, alive, leader] at dead
    have accounted := transport (transport old (reap _ _ off))
      (InitSame.modifyProcess _ caller.process (fun p => {p with reapedUsage := p.reapedUsage.add total})
        (fun _ => rfl))
    have sockets {k u : KernelData} (m : Procs.MemoryFrame k u) : u.sockets = k.sockets := by
      cases m; rfl
    have kept := sockets mem
    exact ⟨memory accounted mem, kept⟩

private theorem waitBody (raw : RawArguments) :
    Files.WriteActions.KernelKeeps Rows (Wait4.execute raw) := by
  have scan (target status usage nohang) : Files.WriteActions.KernelKeeps Rows
      ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target status usage nohang) :=
    fun old ran => (waitScan old (Procs.WaitCall.scan ran)).1
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact scan ..
    | with_reducible apply Files.WriteActions.KernelKeeps.ret
    | with_reducible apply Files.WriteActions.KernelKeeps.stop
    | (intro c l v old ran; contradiction)
    | split

private theorem wake {k : KernelData} (old : Rows k) {tid : Tid} (off : tid ≠ pid1) :
    Rows (k.wakeForSignal tid.toProcessId tid Signal.SIGKILL).1 := by
  unfold KernelData.wakeForSignal
  dsimp only
  split <;> try exact old
  split
  · exact transport old (InitSame.modifyTask_other _ off _ (fun _ => rfl))
  · split <;> try exact old
    rename_i chosen task selected
    have mem := List.mem_of_find?_eq_some selected
    have thread : (chosen,task) ∈ k.threadsInOrder tid.toProcessId := by
      rcases List.mem_append.mp mem with m | m
      · exact (List.dropWhile_sublist _).subset m
      · exact (List.takeWhile_sublist _).subset m
    obtain ⟨row, grp⟩ := InitSame.threadsInOrder_mem thread
    have same : chosen = tid := congrArg ProcessId.leaderTid ((old.2 chosen task row).symm.trans grp)
    exact transport (transport old (InitSame.modifyProcess k tid.toProcessId
      (fun p => {p with signalTarget := some chosen}) (fun _ => rfl)))
      (InitSame.modifyTask_other _ (same ▸ off) (fun t => {t with sharedSignalWake := true}) (fun _ => rfl))

private theorem kill {h s w answers r tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 62)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Rows r.kernel := by
  have parent : tid = pid1 := by
    apply Classical.byContradiction
    intro other
    have allowed := mi.childCalls.pending_number other call
    rw [nr] at allowed
    exact absurd allowed (by decide)
  subst tid
  let args := Engine.syscallArguments call.entry.context
  let target : Tid := ⟨(args.arg1.setWidth 32).toNat⟩
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨active, _⟩ := inv.endpoint.refined.kill.pending _ _ found (.inl phase) (by rw [nr]; rfl)
  obtain ⟨_, _, child, _, _, _, _, lo, hi, arg, _⟩ := active
  have decoded : target = child := by simpa only [target, args, arg] using Contracts.Attempt.setWidth_tid hi
  have off : target ≠ pid1 := by rw [decoded]; intro eq; rw [eq] at lo; exact (by decide : ¬ 1 < pid1.val) lo
  have other : target.toProcessId ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid eq)
  rw [nr] at ran
  apply dispatch (handler := Kill.execute) rfl _ ran
  intro out last run
  obtain ⟨_, _, change⟩ := Procs.KillCall.handlerEffect inv call nr run
  change Contracts.Sink.ChildKillEffect s.external target.toProcessId target last.kernel at change
  generalize eq : last.kernel = k at change ⊢
  cases change with
  | unchanged => exact initial mi
  | queued => exact transport (wake (initial mi) off) (InitSame.modifyProcess_other _ other _)
  | committed => exact transport (wake (initial mi) off) ((InitSame.modifyProcess_other _ other _).trans
      (InitSame.modifyProcess_other _ other _))

/-- Waiting may reap a child. The measured kill targets the monitored child. -/
theorem waitOrKill {h s w answers tid r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (number : (Engine.syscallNumber call.entry.context).toNat ∈ [61, 62])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    InitFacts r.kernel ∧ Procs.TaskLeaders r.kernel := by
  rcases List.mem_cons.mp number with wait | killNr
  · rw [show Engine.syscallNumber call.entry.context = 61 from BitVec.eq_of_toNat_eq wait] at ran
    apply dispatch (handler := fun raw => growingStacks (Wait4.execute raw)) rfl _ ran
    intro out last run
    exact Walk.retry_exit (P := Rows) (Q := fun _ k => Rows k)
      (fun _ a b c d e old => grow old a b c d e) (waitBody _) (initial mi) run
  · exact kill inv mi call (BitVec.eq_of_toNat_eq (by simpa using killNr)) ran

open Files.WriteActions.KernelKeeps
private abbrev Keeps {α : Type} (op : SysM α) := Files.WriteActions.KernelKeeps Rows op

private theorem inspect {α : Type} (f : Context → SysM α)
    (rest : ∀ c, Rows c.kernel → Keeps (f c)) : Keeps (get >>= f) :=
  fun {c _ _} h ran => rest c h h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

private theorem read {α : Type} {op : SysM α} (reads : Walk.Reads op) : Keeps op :=
  fun h ran => reads ran ▸ h

private theorem update (f : KernelData → KernelData) (keep : ∀ k, Rows k → Rows (f k)) :
    Keeps (modifyKernel f) := by rintro _ _ _ h ⟨⟩; exact keep _ h

private theorem modifyCaller (f : Task → Task) (view : ∀ t, initTaskView (f t) = initTaskView t)
    (settled : ∀ t, Pid1Settled t → Pid1Settled (f t)) : Keeps (modifyCurrentTask f) := by
  intro c l v old ran
  obtain ⟨_, t, _, found, kernel⟩ := run_modifyCurrentTask ran
  exact kernel ▸ transport old ((InitSame.refl _).setTask _ found (view t) (settled t))

private theorem growing {α : Type} {op : SysM α} (keep : Keeps op) : Keeps (growingStacks op) :=
  fun h ran => Installs.retry_fields (P := Rows) (Q := Rows) (body := op) (fun _ a b c d e prior => grow prior a b c d e) keep h ran

private theorem returning {k nr raw answers cpu r} (old : Rows k) (op : RawArguments → SysM (BitVec 64))
    (which : catalog.lookup nr = some (Syscalls.Handler.returning op)) (keep : Keeps (op raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Rows r.kernel := by
  apply dispatch which _ ran
  intro out last run
  obtain ⟨_, body, _⟩ := Walk.returning_run run
  exact keep old body

private theorem unchangedTables {k u : KernelData} (old : Rows k) (safe : VM.NoKvm u)
    (tasks : u.tasks = k.tasks := by rfl) (groups : u.processes = k.processes := by rfl)
    (host : u.hostFacts = k.hostFacts := by rfl) (reaper : u.namespaceReaper = k.namespaceReaper := by rfl) :
    Rows u := by
  exact ⟨exitFactsOfRows old.1 (by simp only [KernelData.task?, tasks])
    (by simp only [KernelData.process?, groups]) (congrArg _ host) reaper safe, old.2.of_tables tasks⟩

private theorem install {k : KernelData} (old : Rows k) (table fd) (file : OpenFile) (flag)
    (safe : ∀ obj, file.target ≠ .driver (.kvm obj)) : Rows (k.installOpenFile table fd file flag) := by
  apply unchangedTables old
  refine ⟨?_, old.1.noKvm.vms⟩
  intro id opened lookup
  change (k.openFiles.openFiles.insert k.freshOpenFile file)[id]? = some opened at lookup
  rw [Std.TreeMap.getElem?_insert] at lookup
  split at lookup
  · cases lookup; exact safe
  · exact old.1.noKvm.files _ _ lookup

local macro "row_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact read Walk.Reads.space
  | with_reducible exact read Walk.Reads.table
  | with_reducible exact read (Walk.Reads.limit _)
  | with_reducible exact read (Walk.Reads.reservation ..)
  | with_reducible exact read (Walk.Reads.errors _)
  | with_reducible exact read (Walk.Reads.fault ..)
  | with_reducible exact task
  | with_reducible exact process
  | with_reducible exact current
  | with_reducible apply required
  | with_reducible apply access
  | with_reducible exact answer
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible apply branch
  | with_reducible refine inspect _ (fun _ saved => ?_)
  | with_reducible exact getState
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

set_option maxHeartbeats 4000000 in
private theorem setresid (kind : Setresid.Kind) (raw : RawArguments) : Keeps (Setresid.execute kind raw) := by
  have creds (f : Task → Credentials) : Keeps (modifyCurrentTask fun t => {t with credentials := f t}) :=
    modifyCaller (fun t => {t with credentials := f t}) (fun _ => rfl) (fun _ h => ⟨h.rseq, h.notify, h.phase⟩)
  unfold Setresid.execute
  cases kind <;> dsimp only <;> apply branch
  all_goals repeat' first
    | with_reducible apply creds
    | with_reducible exact read Walk.Reads.peekError
    | row_step

private theorem address (a : BitVec 64) : Keeps (SetTidAddress.execute a) := by
  unfold SetTidAddress.execute
  exact seq current (fun _ => seq (modifyCaller (fun t => {t with clearChildTid := a}) (fun _ => rfl)
    (fun _ h => ⟨h.rseq, h.notify, h.phase⟩)) (fun _ => ret _))

private theorem discardReads : Walk.Reads (discard readAnswer : SysM PUnit) := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ ran
  cases answers <;> cases ran; rfl

/-- `pipe2`'s optional leading `ENFILE`/`ENOMEM` answer (lean-x86) only reads. -/
private theorem allocationReads : Walk.Reads Pipe.Allocation.read := by
  unfold Pipe.Allocation.read readLeadingError?
  repeat' first
    | with_reducible exact Walk.Reads.peekError
    | with_reducible exact discardReads
    | reads_step

private theorem pipe (addr : BitVec 64) (flags : BitVec 32) : Keeps (Pipe.create addr flags) := by
  have putFile (table fd id status flag) : Keeps (modifyKernel fun k =>
      k.installOpenFile table fd {target := .pipe id, offset := 0, status} flag) :=
    update _ (fun _ old => install old table fd {target := .pipe id, offset := 0, status} flag
      (fun _ eq => nomatch eq))
  have newPipe (id : PipeId) : Keeps (modifyKernel fun k => {k with pipes := k.pipes.insert id {}}) :=
    update _ (fun _ old => transport old InitSame.same)
  have write (ptr bytes full) : Keeps (writeUserBytes ptr bytes full) :=
    fun old ran => memory old (.write ran)
  unfold Pipe.create
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  repeat' first
    | with_reducible exact putFile ..
    | with_reducible exact newPipe _
    | with_reducible exact write ..
    | with_reducible exact read allocationReads
    | row_step

private theorem socket (a : Socket.Create.Arguments) : Keeps (Socket.Create.execute a) := by
  intro c l v old ran
  exact Installs.socket_preserves Rows (fun _ _ _ h => transport h InitSame.same)
    (fun k tab fd sockets id status flag h => install (k := {k with sockets}) (transport h InitSame.same)
      tab fd {target := .socket id, offset := 0, status} flag (fun _ eq => nomatch eq)) a old ran

private theorem readTime (clock : Clock) : Keeps (Time.readTime clock) := by
  intro c l v h ran
  obtain ⟨_, kernel⟩ := Contracts.Sink.read_time_kernel ran
  exact kernel ▸ transport h InitSame.same

private theorem sleepBody (args : Time.Nanosleep.Arguments) : Keeps (Time.Nanosleep.execute args) :=
  Procs.sleep_outcomes (S := Rows) (T := fun _ => Rows) args (fun _ _ h => h)
    (modifyCaller (fun t => {t with restartBlock := none}) (fun _ => rfl) (fun _ h => ⟨h.rseq, h.notify, h.phase⟩)) readTime
    (fun _ {ctx last out} h ran => blocked h ran)

local macro "mappingPrivate" n:ident : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Machine.ProcessMappings (`ProvableZdr.Gate.Proof.Procs ++ n.getId)))

private theorem protect (a : Memory.Mprotect.Arguments) : Keeps (Memory.Mprotect.execute a) := by
  unfold Memory.Mprotect.execute
  repeat' first
    | (apply effect; exact memory (by assumption) ((mappingPrivate protect_frame) _ _ _ _ _))
    | with_reducible exact read ((mappingPrivate range_choice) _ _)
    | row_step

private theorem unmap (a : Memory.Munmap.Arguments) : Keeps (Memory.Munmap.execute a) := by
  unfold Memory.Munmap.execute
  repeat' first
    | (apply effect; exact memory (by assumption) ((mappingPrivate unmap_frame) _ _ _ _))
    | with_reducible exact read ((mappingPrivate unmap_choice) _ _)
    | row_step

/-- lean-x86: brk's reply is `Choice.read`. -/
private theorem brkChoice (unresolved crosses : Bool) : Walk.Reads (Memory.Brk.Choice.read unresolved crosses) := by
  unfold Memory.Brk.Choice.read
  repeat' reads_step

set_option maxHeartbeats 2000000 in
private theorem brk (a : Memory.Brk.Arguments) : Keeps (Memory.Brk.execute a) := by
  unfold Memory.Brk.execute
  repeat' first
    | with_reducible exact read (brkChoice ..)
    | (apply update; intro _ h; apply memory h; first | exact Procs.MemoryFrame.modifySpace .. | exact Procs.MemoryFrame.fresh ..)
    | with_reducible exact read ((mappingPrivate data_refusal) _ _ _)
    | row_step

/-- At boot the image has no KVM device. Each recorded edge keeps the metadata of all
inodes other than 7 and permits only a regular file at inode 7. -/
theorem noKvmDevice_of_history {h s} (reached : Reached installed h s)
    (files : ∀ e ∈ h, OnlyModelFile e) : NoKvmDevice s.external := by
  induction reached with
  | boot ok loaded => exact NoKvmDevice.boot ok loaded
  | @snoc pre before d after es _ _ ih =>
    let edge : Edge := ⟨before, d, after, es⟩
    have prior := ih (fun e mem => files e (List.mem_append_left _ mem))
    have step := files edge (by simp [edge])
    intro inode md found
    by_cases model : inode = 7
    · subst inode
      have regular := (step.2.2.2.1 md found).1
      rw [regular]
      nofun
    · exact prior inode md ((step.2.2.2.2.2.1 inode model).trans found)

private theorem fill (k : KernelData) (file : FileId) (indices : List Nat) : InitSame k (k.fillHoles file indices) := by
  induction indices generalizing k with
  | nil => exact .refl _
  | cons i tail ih =>
    unfold KernelData.fillHoles
    rw [List.foldl_cons]
    apply InitSame.trans _ (ih _)
    repeat' first | exact InitSame.same | split

private theorem sync (k : KernelData) (file : FileId) : InitSame k (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact .refl _
  · split
    · exact (fill _ _ _).trans InitSame.same
    · exact fill _ _ _

private theorem truncateContents (k : KernelData) (file size) : InitSame k (k.truncateFileContents file size) := by
  unfold KernelData.truncateFileContents
  split <;> first | exact .refl _ | exact InitSame.trans InitSame.same (sync _ _)

private theorem truncateFile (k : KernelData) (file size cred) : InitSame k (k.truncateFile file size cred) := by
  unfold KernelData.truncateFile
  split <;> first | exact .refl _ | exact (truncateContents _ _ _).trans InitSame.same

open LinuxUser.Syscalls.Files in
private theorem openEffect {k rs req} (h : Rows k) (device : NoKvmDevice k) (choice : Open.Choice k rs req) :
    Rows (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting res path copy file md lookup _ target opened got =>
    obtain ⟨rfl, safe⟩ := NoKvmDevice.openTarget device (NoKvmDevice.openLookup_found lookup) got
    apply install (file := {target := target, offset := 0, status := Open.openStatus req.flags}) ?_ _ _ _ safe
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split <;> first | exact h | exact transport h (truncateFile _ _ _ _)
  | created res _ _ parent name md _ inode _ =>
    apply install (file := {target := .file _, offset := 0, status := Open.openStatus req.flags})
    · intro o eq; cases eq
    · exact transport h InitSame.same
  | failed err why =>
    cases why <;> first | exact h | exact transport h InitSame.same | skip
    case truncation st => cases st <;> first | exact h | exact transport h (truncateContents _ _ _)

open LinuxUser.Syscalls.Files in
private theorem openCall {h s w raw answers cpu r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (ran : Syscalls.execute s.external 2 raw answers cpu = .ok r) : Rows r.kernel := by
  apply dispatch (handler := Syscalls.Handler.returning fun raw => growingStacks (Open.execute (.decode raw))) rfl _ ran
  intro out last run
  obtain ⟨_, body, _⟩ := Walk.returning_run run
  refine Installs.retry_fields (P := fun k => Rows k ∧ NoKvmDevice k) (Q := Rows)
    (fun _ a b c d e prior => ⟨grow prior.1 a b c d e, NoKvmDevice.grow prior.2⟩)
    (fun {ctx last v} prior accepted => ?_) ⟨initial mi, noKvmDevice_of_history inv.reached
      (fun e mem => (inv.edges e mem).files)⟩ body
  obtain ⟨rs, choice, _, result, _⟩ := Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) accepted
  exact result ▸ openEffect prior.1 prior.2 choice

namespace SeekRows
open LinuxUser.Syscalls.Files

/-- lean-x86: `Procs.Seek.body_preserves` walks lseek for any row predicate kept by an
offset update. -/
private theorem body (args : Lseek.Arguments) : Keeps (Lseek.execute args) :=
  Procs.Seek.body_preserves (S := Rows) (fun h hit _ => unchangedTables h
    (VM.noKvm_setOpenFileOffset h.1.noKvm _ _ _ (h.1.noKvm.files _ _ hit))) args

end SeekRows

namespace MappingRows

/-- lean-x86: `Procs.MmapCall.body_preserves` walks mmap for any row predicate kept by
memory frames and file syncs. -/
private theorem handler (args) : Keeps (Memory.Mmap.execute args) :=
  Procs.MmapCall.body_preserves (S := Rows) (fun h m => memory h m) (fun h f => transport h (sync _ f)) args

end MappingRows

local macro "limitChoiceForRows" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Gate.Proof.Machine.ProcessLimits `ProvableZdr.Gate.Proof.Procs.limit_choice))
private theorem return_effect {k} (v : BitVec 64) (h : Rows k) :
    Keeps (applyEffect (Effect.returning v k)) :=
  effect (e := Effect.returning v k) h

private theorem putKernel {k} (h : Rows k) : Keeps (setKernel k) := by
  rintro _ _ _ _ ⟨⟩; exact h

/-- lean-x86: a counted copy-out is `writeUserBytesEnd`, compared with `.completed`. -/
private theorem writeCounted (addr bytes n full) : Keeps (writeUserBytesWithCount addr bytes n full) := by
  have ended (n) : Keeps (writeUserBytesEnd addr bytes n full) :=
    fun old run => memory old (Procs.MemoryFrame.writeEnd run)
  unfold writeUserBytesWithCount
  repeat' first | with_reducible apply ended | row_step

/-- lean-x86: `storePair` installs the kernel, then copies the old pair out. -/
private theorem store_pair {k} (h : Rows k) (addr pair n) :
    Keeps (Prlimit64.storePair k addr pair n) := by
  unfold Prlimit64.storePair
  repeat' first
    | with_reducible exact putKernel h
    | with_reducible apply writeCounted
    | row_step

private theorem set_limit {k} (h : Rows k) (pid : ProcessId) (resource : Nat) (limit : ResourceLimit) :
    Rows (k.modifyProcess pid fun p => {p with limits := p.limits.insert resource limit}) :=
  transport h (InitSame.modifyProcess _ _ _ (fun _ => rfl))

set_option maxHeartbeats 800000 in
private theorem limit_body (args : Prlimit64.Arguments) : Keeps (Prlimit64.execute args) := by
  unfold Prlimit64.execute
  repeat' first
    | (apply return_effect; first | assumption | apply set_limit; assumption)
    | (apply store_pair; first | assumption | apply set_limit; assumption)
    | with_reducible exact read (limitChoiceForRows _ _ _)
    | with_reducible refine inspect _ (fun _ saved => ?_)
    | row_step

/-- lean-x86: `Procs.random_body_preserves_copy` walks getrandom (its `Choice.read` and
`readBytes`) for any row predicate kept by copies and the readiness mark. -/
private theorem random (args : Getrandom.Arguments) : Keeps (Getrandom.execute args) :=
  Procs.random_body_preserves_copy (S := Rows) (fun h copied => memory h (.copy copied))
    (fun h => transport h InitSame.same) args

/-- lean-x86: clock_gettime's reply is `Choice.read`, an optional leading `EINVAL`, then
`readTime`. -/
private theorem clockChoice (clock : Clock) : Keeps (Time.ClockGettime.Choice.read clock) := by
  unfold Time.ClockGettime.Choice.read readLeadingError?
  repeat' first
    | with_reducible apply readTime
    | with_reducible exact read Walk.Reads.peekError
    | with_reducible exact read discardReads
    | row_step

private theorem clockBody (args : Time.ClockGettime.Arguments) : Keeps (Time.ClockGettime.execute args) := by
  have sample (v : Option Nat) : Keeps (modifyCurrentTask fun t => {t with processCpuSample := v}) :=
    modifyCaller (fun t => {t with processCpuSample := v}) (fun _ => rfl) (fun _ h => ⟨h.rseq, h.notify, h.phase⟩)
  have write (p bs full) : Keeps (writeUserBytes p bs full) := fun h run => memory h (.write run)
  unfold Time.ClockGettime.execute
  repeat' first
    | with_reducible apply readTime
    | with_reducible apply clockChoice
    | with_reducible exact read ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessClock ProvableZdr.Gate.Proof.Procs.read_clock) _)
    | with_reducible apply write
    | with_reducible apply sample
    | (apply update; intro k h; apply transport h; apply InitSame.modifyProcess; intro p; rfl)
    | row_step

private theorem releaseChecked {k u : KernelData} {fd es}
    (ran : k.releaseOpenFileCheckedE fd = .ok (u,es)) (sockets : OnlyVsockSockets k) (old : Rows k) : Rows u :=
  ⟨ResumeFacts.releaseOne old.1 sockets ran, old.2.of_tables (Quiet.releaseChecked sockets ran).tasks⟩

open LinuxUser.Syscalls.Files in
private theorem descriptor {s : KernelState} {nr raw answers cpu r} (mi : MachineInv s)
    (which : nr = 3 ∨ nr = 33) (ran : Syscalls.execute s.external nr raw answers cpu = .ok r) : Rows r.kernel := by
  have old := initial mi
  rcases which with rfl | rfl
  · apply dispatch (handler := Syscalls.Handler.returning fun raw => Close.execute (.decode raw)) rfl _ ran
    intro out l run
    obtain ⟨_, body, _⟩ := Walk.returning_run run
    rcases Files.close_run_release _ body with same | ⟨table, fd, file, es, released⟩
    · exact same ▸ old
    · exact releaseChecked released mi.sockets (transport old InitSame.same)
  · apply dispatch (handler := Syscalls.Handler.returning fun raw => Dup2.execute (.decode raw)) rfl _ ran
    intro out l run
    obtain ⟨_, body, _⟩ := Walk.returning_run run
    rcases Installs.dup2_run _ body with same | ⟨_, caller, d, _, _, _, placed | ⟨file, es, released⟩⟩
    · exact same ▸ old
    · exact placed ▸ transport old InitSame.same
    · exact releaseChecked released mi.sockets (transport old InitSame.same)

namespace ConnectRows
open LinuxUser.Syscalls.Socket Walk

/-- The connect body (lean-x86: `awaitConnection`, the request errors and
`Network.emit`) is walked by `Procs.ConnectCall.body_preserves`; the rows give it the socket state
update and the connect wait. -/
theorem dispatchConnect {k raw answers cpu r} (old : Rows k) (net : OnlyVsockSockets k)
    (ran : Syscalls.execute k 42 raw answers cpu = .ok r) : Rows r.kernel := by
  have setState (id st) : Keeps ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
    rintro c _ _ h ⟨⟩; exact transport h InitSame.same
  apply dispatch (handler := fun a => growingStacks (Connect.execute (.decode a))) rfl _ ran
  intro out mid run
  refine Walk.retry_exit (P := fun k => Rows k ∧ OnlyVsockSockets k) (Q := fun _ => Rows)
    (fun k a b c d e h => ⟨grow h.1 a b c d e, ?_⟩)
    (Procs.ConnectCall.body_preserves (S := Rows) (Q := fun _ => Rows) (fun _ {_} h => h) setState
      (fun _ {_ _ _} h run => blocked h run) _) ⟨old, net⟩ run
  unfold StackGrowth.grow
  split <;> exact h.2

end ConnectRows

open LinuxUser.Syscalls.Files in
/-- The scalar calls and descriptor operations preserve both init rows and group leadership. -/
theorem scalarOrDescriptor {h s w answers tid r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (number : (Engine.syscallNumber call.entry.context).toNat ∈
      [2, 3, 8, 9, 10, 11, 12, 16, 33, 34, 41, 42, 117, 119, 158, 218, 228, 230, 293, 302, 318])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    InitFacts r.kernel ∧ Procs.TaskLeaders r.kernel := by
  have old := initial mi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at number
  rcases number with n2 | n3 | n8 | n9 | n10 | n11 | n12 | n16 | n33 | n34 | n41 | n42 | n117 | n119 | n158 | n218 | n228 | n230 | n293 | n302 | n318
  · rw [show Engine.syscallNumber call.entry.context = 2 from BitVec.eq_of_toNat_eq n2] at ran
    exact openCall inv mi ran
  · rw [show Engine.syscallNumber call.entry.context = 3 from BitVec.eq_of_toNat_eq n3] at ran
    exact descriptor mi (.inl rfl) ran
  · rw [show Engine.syscallNumber call.entry.context = 8 from BitVec.eq_of_toNat_eq n8] at ran
    exact returning old (fun a => Lseek.execute (.decode a)) rfl (SeekRows.body _) ran
  · rw [show Engine.syscallNumber call.entry.context = 9 from BitVec.eq_of_toNat_eq n9] at ran
    exact returning old (fun a => Memory.Mmap.execute (.decode a)) rfl (MappingRows.handler _) ran
  · rw [show Engine.syscallNumber call.entry.context = 10 from BitVec.eq_of_toNat_eq n10] at ran
    exact returning old (fun a => Memory.Mprotect.execute (.decode a)) rfl (protect _) ran
  · rw [show Engine.syscallNumber call.entry.context = 11 from BitVec.eq_of_toNat_eq n11] at ran
    exact returning old (fun a => Memory.Munmap.execute (.decode a)) rfl (unmap _) ran
  · rw [show Engine.syscallNumber call.entry.context = 12 from BitVec.eq_of_toNat_eq n12] at ran
    exact returning old (fun a => Memory.Brk.execute (.decode a)) rfl (brk _) ran
  · have nr : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq n16
    have site := ChildCases.ioctlSite mi call nr
    rw [nr] at ran
    apply dispatch (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ ran
    intro out mid run
    exact (Procs.ioctl_body_preserves (S := Rows) (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩)
      _ (fun _ a b c d e h => grow h a b c d e) memory (fun _ h => transport h InitSame.same) old site run).1
  · rw [show Engine.syscallNumber call.entry.context = 33 from BitVec.eq_of_toNat_eq n33] at ran
    exact descriptor mi (.inr rfl) ran
  · rw [show Engine.syscallNumber call.entry.context = 34 from BitVec.eq_of_toNat_eq n34] at ran
    exact dispatch (handler := fun _ => Pause.execute) rfl (fun body => blocked old body) ran
  · rw [show Engine.syscallNumber call.entry.context = 41 from BitVec.eq_of_toNat_eq n41] at ran
    exact returning old (fun a => Socket.Create.execute (.decode a)) rfl (socket _) ran
  · rw [show Engine.syscallNumber call.entry.context = 42 from BitVec.eq_of_toNat_eq n42] at ran
    exact ConnectRows.dispatchConnect old mi.sockets ran
  · rw [show Engine.syscallNumber call.entry.context = 117 from BitVec.eq_of_toNat_eq n117] at ran
    exact returning old (Setresid.execute .user) rfl (setresid _ _) ran
  · rw [show Engine.syscallNumber call.entry.context = 119 from BitVec.eq_of_toNat_eq n119] at ran
    exact returning old (Setresid.execute .group) rfl (setresid _ _) ran
  · exact arch mi call (BitVec.eq_of_toNat_eq n158) ran
  · rw [show Engine.syscallNumber call.entry.context = 218 from BitVec.eq_of_toNat_eq n218] at ran
    exact returning old (fun a => SetTidAddress.execute a.arg1) rfl (address _) ran
  · rw [show Engine.syscallNumber call.entry.context = 228 from BitVec.eq_of_toNat_eq n228] at ran
    exact returning old (fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl (growing (clockBody _)) ran
  · rw [show Engine.syscallNumber call.entry.context = 230 from BitVec.eq_of_toNat_eq n230] at ran
    exact dispatch (handler := fun a => growingStacks (Time.Nanosleep.execute (.decode a))) rfl (fun body => growing (sleepBody _) old body) ran
  · rw [show Engine.syscallNumber call.entry.context = 293 from BitVec.eq_of_toNat_eq n293] at ran
    exact returning old (fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl (growing (pipe _ _)) ran
  · rw [show Engine.syscallNumber call.entry.context = 302 from BitVec.eq_of_toNat_eq n302] at ran
    exact returning old (fun a => growingStacks (Prlimit64.execute (.decode a))) rfl (growing (limit_body _)) ran
  · rw [show Engine.syscallNumber call.entry.context = 318 from BitVec.eq_of_toNat_eq n318] at ran
    exact returning old (fun a => growingStacks (Getrandom.execute (.decode a))) rfl (growing (random _)) ran

end Handler

open LinuxUser.Syscalls ProvableZdr.Gate.Proof.Procs

/-- Reaping a child can change the target of init's blocked wait to a stale PID. -/
private theorem reapExitFacts {k : KernelData} (old : InitFacts k) {pid : ProcessId}
    (other : pid ≠ .namespaceInit) : InitFacts (k.reapProcess pid) :=
  (Handler.reap k pid other).facts old

private theorem notifyExitFacts {ctx last : Context} {tid task work child out}
    (active : ExitGroupCall.Active child ctx.kernel) (old : InitFacts ctx.kernel)
    (off : tid ≠ pid1) (selected : ctx.kernel.current = some tid)
    (owner : ctx.kernel.task? tid = some task) (stage : work.stage = .notify)
    (ran : (Exit.advance work).run ctx = .ok (out, last)) : InitFacts last.kernel := by
  have facts := active.handler.facts
  have leader := facts.leaders tid task owner
  obtain ⟨g, group⟩ := row_process facts.tasks owner
  rw [leader] at group
  let k := VM.retireExitTask ctx.kernel tid tid.toProcessId
  have ret : Retirement ctx.kernel k tid := Retirement.retire _ _ _ _ owner group
  have other : tid.toProcessId ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid eq)
  have tables := ret.rest
  simp only [restView, Prod.mk.injEq] at tables
  have groupAt := ret.other .namespaceInit other
  have kept : InitFacts k := exitFactsOfRows old (by rw [ret.task, ite_eq_right off]) groupAt
    ret.root tables.2.2.2.2.2.2.1
    ⟨by simpa only [tables.2.2.2.2.1] using old.noKvm.files,
     by simpa only [tables.2.2.2.2.2.1] using old.noKvm.vms⟩
  obtain ⟨_, p, _, present, _⟩ := ret.group
  obtain ⟨next, finish, choice⟩ := finish_child_cases
    ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitNotify ProvableZdr.Gate.Proof.Procs.Retirement.parents)
      ret facts.parents) kept.process kept.quiet
    (fun q hit => active.handler.ready.actions .namespaceInit q (groupAt.symm.trans hit) _)
    other present (p.groupExit.getD work.status) work.status
  have same : k = (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.removedLeader)
      ctx.kernel tid task.process := by
    simp only [leader, k, VM.retireExitTask, show tid.toProcessId.leaderTid = tid from rfl,
      beq_self_eq_true, ite_true]
    rfl
  have noChildren := ret.noChildren facts off
  have noMembers := ret.noMembers facts.leaders
  rw [← leader, same] at present finish noMembers
  rw [same] at noChildren
  have body := notify_stage_of_last_leader selected (by simp [KernelData.currentTask?, selected, owner])
    stage (by rw [leader]; rfl) (leader ▸ other) noChildren noMembers present finish
  have eq := (Prod.mk.inj (Except.ok.inj (ran.symm.trans body))).2
  rw [eq]
  let marked := k.modifyProcess tid.toProcessId fun q =>
    {q with groupExit := some (p.groupExit.getD work.status), leaderExitStatus := some work.status}
  have markedFacts : InitFacts marked := exitFactsOfRows kept rfl
    (((ret.publish _ _).other .namespaceInit other).trans groupAt.symm) rfl rfl
    ⟨kept.noKvm.files, kept.noKvm.vms⟩
  rcases choice with rfl | rfl
  · exact markedFacts
  · exact reapExitFacts markedFacts other

/-- Reply leaf, one stage of an exit (`Syscalls.advanceExit`). -/
theorem replyExit {h s w answers t task work r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (current : s.external.current = some t)
    (found : s.external.task? t = some task) (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) =
      .ok r) : InitReply r := by
  obtain ⟨child, facts⟩ := mi.procs
  have off : t ≠ pid1 := by
    rintro rfl
    have good := (mi.pid1.settled _ found).phase
    simp [phase, GoodPhase] at good
  obtain ⟨departs, noRestore⟩ := ChildCases.childExitDeparts inv mi current found phase ran
  refine ⟨?_, (departs.ready (.of_process mi.pid1.pid1Process mi.defaultActions)).actions, ?_, noRestore.1⟩
  · obtain ⟨last, body, ker⟩ := Walk.runOutcome_ok ran
    rw [ker]
    refine Walk.retry_exit
      (P := fun k => ExitGroupCall.Active child k ∧ InitFacts k ∧ k.current = some t ∧ k.task? t = some task)
      (Q := fun _ k => InitFacts k) ?_ ?_
      ⟨.of_machine mi facts, init mi.pid1, current, found⟩ body
    · rintro k id start count perm kind ⟨active, old, sel, hit⟩
      refine ⟨active.grow .., ?_⟩
      unfold StackGrowth.grow
      split <;> exact ⟨exitFactsOfRows old rfl rfl rfl rfl ⟨old.noKvm.files, old.noKvm.vms⟩, sel, hit⟩
    · rintro ctx last out ⟨active, old, sel, hit⟩ raw
      cases stage : work.stage with
      | cleanup =>
        obtain ⟨_, mid, next, frame, eq⟩ := exit_cleanup_body active.handler.facts sel hit stage raw
        rw [eq]
        cases frame
        refine exitFactsOfRows old ?_ rfl rfl rfl ⟨old.noKvm.files, old.noKvm.vms⟩
        change (KernelData.modifyTask _ t _).task? pid1 = _
        rw [LinuxUserProofs.task?_modifyTask, ite_eq_right off]
        rfl
      | release =>
        obtain ⟨_, h, net, tasks, groups⟩ := exit_release_body active.handler active.sockets sel hit phase stage raw
        have same : last.kernel.task? pid1 = ctx.kernel.task? pid1 := by
          change last.kernel.tasks.get? pid1 = _
          rw [tasks]
          exact (VM.finishExitStage_task _ _ _ _ _).trans (ite_eq_right off)
        have kept := active.rows h net same (by simp only [KernelData.process?, groups])
        exact ⟨kept.quiet, kept.init, h.noKvm, fun v row => old.settled v (same.symm.trans row)⟩
      | notify => exact notifyExitFacts active old off sel hit stage raw
  · intro id new row
    obtain ⟨prev, was, _, _, proc, _⟩ := departs.tasks id new row
    exact proc.trans (facts.leaders id prev was)

namespace Handler
open ProvableZdr.Gate.Proof.Procs ProvableZdr.Gate.Proof.Procs.ExitGroupCall Walk

private theorem stageRows {ctx last : Context} {tid task work child clear out}
    (active : Active child ctx.kernel) (old : Rows ctx.kernel) (off : tid ≠ pid1)
    (sel : ctx.kernel.current = some tid) (hit : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work)
    (raw : (Exit.advance work clear).run ctx = .ok (out,last)) : Rows last.kernel := by
  have leaders : TaskLeaders last.kernel := (active.stage sel hit phase off raw).facts.leaders
  refine ⟨?_, leaders⟩
  cases stage : work.stage with
  | cleanup =>
    obtain ⟨_, mid, next, frame, eq⟩ := exit_cleanup_body active.handler.facts sel hit stage raw
    rw [eq]
    have step := InitSame.modifyTask_other mid off (fun t => {t with phase := .exiting next}) (fun _ => rfl)
    exact (transport (transport (memory old frame) step) (InitSame.current _ none)).1
  | release =>
    obtain ⟨_, h, net, tasks, groups⟩ := exit_release_body active.handler active.sockets sel hit phase stage raw
    have same : last.kernel.task? pid1 = ctx.kernel.task? pid1 := by
      change last.kernel.tasks.get? pid1 = _
      rw [tasks]
      exact (VM.finishExitStage_task _ _ _ _ _).trans (ite_eq_right off)
    have kept := active.rows h net same (by simp only [KernelData.process?, groups])
    exact ⟨kept.quiet, kept.init, h.noKvm, fun t row => old.1.settled t (same.symm.trans row)⟩
  | notify =>
    apply notifyExitFacts active old.1 off sel hit stage
    simpa only [Exit.advance, stage] using raw

private theorem stagesRows {ctx last : Context} {tid child due clear v}
    (start : State tid child {ctx.kernel with current := none} ∧ Rows ctx.kernel) (off : tid ≠ pid1)
    (ran : (Exit.runStages tid due clear).run ctx = .ok (v,last)) : Rows last.kernel := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, _, looped, tail⟩ := run_bind_ok ran
  cases tail
  apply And.right (a := State tid child {last.kernel with current := none})
  apply loop_kept (I := fun k => State tid child {k with current := none} ∧ Rows k) _ _ _ start looped
  intro due _ c l v inv body
  have body := Transfers.run_get_bind body
  try dsimp only at body
  split at body
  · rename_i work workAt
    split at body
    · obtain ⟨_, c1, set, rest⟩ := run_bind_ok body
      cases set
      obtain ⟨_, c2, advanced, tail⟩ := run_bind_ok rest
      cases tail
      cases hit : c.kernel.task? tid with
      | none => rw [hit] at workAt; cases workAt
      | some t =>
        have phase : t.phase = .exiting work := by
          rw [hit] at workAt
          change t.exitWork = some work at workAt
          unfold Task.exitWork at workAt
          split at workAt <;> cases workAt
          assumption
        obtain ⟨state, old⟩ := inv
        cases state with
        | removed _ gone => exact (Option.some_ne_none _ (hit.symm.trans gone)).elim
        | active s =>
          have f := s.handler.facts.select (t := tid) (target := t) hit
            (fun _ _ h => by rw [phase] at h; cases h) (fun h => by rw [phase] at h; cases h) (by rw [phase]; rfl)
          have selected := s.selection (some tid) f
          have valid := stageRows (ctx := {c with kernel := {c.kernel with current := some tid}})
            selected (transport old InitSame.same) off rfl hit phase advanced
          exact ⟨selected.stage (ctx := {c with kernel := {c.kernel with current := some tid}})
            rfl hit phase off advanced, valid⟩
    · cases body; exact inv
  · cases body; exact inv

private theorem exitGroupBody {ctx last : Context} {tid task status out child}
    (h : Active child ctx.kernel) (old : Rows ctx.kernel) (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (off : tid ≠ pid1) (ran : (Exit.group status).run ctx = .ok (out,last)) :
    Rows last.kernel := by
  unfold Exit.group at ran
  obtain ⟨caller, c1, getId, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, selected⟩ := run_getCurrent getId
  rw [eq1] at ran
  clear eq1 c1 getId
  obtain rfl : tid = caller := Option.some.inj (cur.symm.trans selected)
  obtain ⟨running, c2, getTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, hit⟩ := run_getCurrentTask getTask
  rw [eq2] at ran
  clear eq2 c2 getTask
  obtain rfl : task = running := by simpa [KernelData.currentTask?, cur, row] using hit
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  obtain ⟨_, c3, checked, ran⟩ := run_bind_ok ran
  rw [Files.check_init_exit_eq] at checked
  cases allowed : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at checked; contradiction
  | ok permitted =>
    simp only [allowed, liftRequire] at checked
    cases checked
    obtain ⟨ids, c4, committed, ran⟩ := run_bind_ok ran
    have solo := (Files.commit_group_frame committed).1.trans (members h.handler.facts.leaders row)
    have after := commit h row off committed
    have childGroup : task.process ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid
      ((old.2 tid task row).symm.trans eq))
    obtain ⟨t, source, parent, _⟩ := old.1.process.task
    have initGroup : ∀ u, ctx.kernel.task? pid1 = some u → u.process = .namespaceInit := by
      intro u hit
      cases Option.some.inj (source.symm.trans hit)
      exact parent
    have old3 := transport old (InitSame.commit_group initGroup childGroup committed)
    have ran := run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    -- lean-x86: `Exit.YieldChoice.read` and `Exit.LastHolderChoice.read` replace
    -- `yieldRequested` and the clear-tid answer; both only read.
    have same5 := Walk.Reads.yieldChoice asked
    split at ran
    · obtain ⟨_, _, set, finish⟩ := run_bind_ok ran
      cases set; cases finish
      exact transport (same5 ▸ old3) InitSame.same
    · have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨choice, c6, read, ran⟩ := run_bind_ok ran
      have same6 := Walk.Reads.lastHolder _ _ read
      have finish {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome} (prior : Active child {c.kernel with current := none}) (old4 : Rows c.kernel)
          (idle : ∀ x r, (x.fst != tid && ids.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit))
          (body : (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l)) :
          Rows l.kernel := by
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        have arrived := stagesRows ⟨.active prior, old4⟩ off staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        refine loop_kept (I := Rows) _ _
          (fun x _ c l v inv step => ?_) arrived looped
        have skip : (x.fst != tid && ids.any fun m => m.fst == x.fst) = false := by
          rw [solo]
          by_cases eq : x.1 = tid <;> simp [eq, Ne.symm]
        rw [idle x ⟨⟩ skip] at step
        cases step; exact inv
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish (same6 ▸ same5 ▸ after) (same6 ▸ same5 ▸ old3)
        (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran


private theorem exitGroup {s : KernelState} {answers tid r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Rows r.kernel := by
  obtain ⟨child, facts⟩ := mi.procs
  obtain ⟨cur, hit, phase⟩ := pendingSyscall_lookup call
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_, _, regs⟩ := mi.pid1Ctx.pending hit phase
    have list := regs.1.allowed
    rw [nr] at list
    exact absurd list (by decide)
  rw [nr] at ran
  apply dispatch (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl _ ran
  intro out mid body
  refine Walk.retry_exit (P := fun k => Active child k ∧ Rows k ∧ k.current = some tid ∧ k.task? tid = some call.task)
    (Q := fun _ => Rows) (fun k a b c d e h => ⟨h.1.grow .., grow h.2.1 a b c d e, ?_⟩)
    (fun h one => exitGroupBody h.1 h.2.1 h.2.2.1 h.2.2.2 off one)
    ⟨.of_machine mi facts, initial mi, cur, hit⟩ body
  unfold StackGrowth.grow
  split <;> exact h.2.2

namespace ExecRows
open Execs

private theorem afterChild {k u child} (old : Rows k) (post : HandlerState child u)
    (task : u.task? pid1 = k.task? pid1) (group : u.process? .namespaceInit = k.process? .namespaceInit) : Rows u := by
  obtain ⟨p, row, alive, _⟩ := old.1.process.group
  have reaper := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitStages
    ProvableZdr.Gate.Proof.Procs.ExitGroupCall.Active.reaper) post.facts (group.trans row) alive
  exact ⟨exitFactsOfRows old.1 task group (post.ready.root.trans old.1.process.rootNamespace.symm)
    (reaper.trans old.1.process.reaper.symm) post.noKvm, post.facts.leaders⟩

private theorem fatal {ctx last : Context} {file out tid caller}
    (old : Rows ctx.kernel) (current : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some caller) (off : tid ≠ pid1)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out,last)) : Rows last.kernel := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  intro ran
  obtain ⟨running, c1, got, tail⟩ := run_bind_ok ran
  obtain ⟨same, cur⟩ := run_getCurrentTask got
  rw [same] at tail
  obtain rfl : caller = running := by simpa [KernelData.currentTask?, current, found] using cur
  obtain ⟨_, _, log, tail⟩ := run_bind_ok tail
  cases log
  obtain ⟨_, _, set, body⟩ := run_bind_ok tail
  cases set
  have other : caller.process ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid
    ((old.2 tid caller found).symm.trans eq))
  have eq : ctx.kernel.clearUnkillable caller.process = ctx.kernel := by simp [KernelData.clearUnkillable, other]
  obtain ⟨t, hit, proc, _⟩ := old.1.process.task
  have initAt : (ctx.kernel.clearUnkillable caller.process).task? pid1 = some t := by rw [eq]; exact hit
  exact transport (k := ctx.kernel.clearUnkillable caller.process) (by rw [eq]; exact old)
    (InitSame.fatal_child ⟨t, initAt, proc⟩ other body)

private theorem complete {ctx last : Context} {tid task entry child work out}
    (old : Rows ctx.kernel) (h : HandlerState child ctx.kernel) (net : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) : Rows last.kernel := by
  have leader := congrArg ProcessId.leaderTid (h.facts.leaders tid task found)
  change task.process.leaderTid = tid at leader
  unfold Execve.complete at ran
  obtain ⟨caller, c1, gotCurrent, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, selected⟩ := run_getCurrent gotCurrent
  rw [eq1] at ran
  clear eq1 gotCurrent c1
  obtain rfl : tid = caller := Option.some.inj (current.symm.trans selected)
  obtain ⟨running, c2, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, cur⟩ := run_getCurrentTask gotTask
  rw [eq2] at ran
  clear eq2 gotTask c2
  obtain rfl : task = running := by simpa [KernelData.currentTask?, current, found] using cur
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  have ran := Walk.run_unless ran
  simp only [leader, beq_self_eq_true, ite_true] at ran
  obtain ⟨_, c3, set, ran⟩ := run_bind_ok ran
  obtain ⟨v4, c4, cleaned, ran⟩ := run_bind_ok ran
  have cleaned' : (Exit.cleanup tid task (Exit.mmShared c3.kernel tid task)).run c3 = .ok ((),c4) := by
    cases set; exact cleaned
  have cleanup {c : Context} (before : HandlerState child c.kernel)
      (atTid : c.kernel.task? tid = some {task with threadOrder := 0})
      (selected : c.kernel.current = some tid)
      (run : (Exit.cleanup tid task (Exit.mmShared c.kernel tid task)).run c = .ok ((),c4)) :
      HandlerState child c4.kernel ∧ c4.kernel.current = some tid ∧
        c4.kernel.task? tid = some {task with threadOrder := 0} := by
    have frame := MemoryFrame.exitCleanup before.facts.waits run
    refine ⟨before.memory frame, ?_⟩
    have carry {u : KernelData} (fr : MemoryFrame c.kernel u) : u.current = some tid ∧
        u.task? tid = some {task with threadOrder := 0} := by cases fr; exact ⟨selected, atTid⟩
    exact carry frame
  have start : HandlerState child c3.kernel ∧ c3.kernel.task? tid = some {task with threadOrder := 0} := by
    cases set
    apply ExecCall.beforeCleanup h off found ph <;> rfl
  have other : task.process ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid
    ((old.2 tid task found).symm.trans eq))
  have old3 : Rows c3.kernel := by
    apply afterChild old start.1
    · cases set
      simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
        Std.TreeMap.getElem?_erase, tid_compare_eq, ite_eq_right off]
      rfl
    · cases set
      change (ctx.kernel.modifyProcess task.process _).process? .namespaceInit = _
      rw [Procs.process?_modifyProcess, ite_eq_right other]
  have sel3 : c3.kernel.current = some tid := by cases set; rfl
  obtain ⟨h4,cur4,row4⟩ := cleanup start.1 start.2 sel3 cleaned'
  have old4 := memory old3 (MemoryFrame.exitCleanup start.1.facts.waits cleaned')
  have net3 : OnlyVsockSockets c3.kernel := by cases set; exact fun id sock hit => net id sock hit
  have net4 : OnlyVsockSockets c4.kernel := Files.exit_cleanup_protocols _ _ _ net3 cleaned'
  obtain ⟨_, c5, modded, ran⟩ := run_bind_ok ran
  obtain ⟨tid', task4, sel4, hit4, eq5⟩ := run_modifyCurrentTask modded
  obtain rfl : tid' = tid := Option.some.inj (sel4.symm.trans cur4)
  obtain rfl : task4 = {task with threadOrder := 0} := Option.some.inj (hit4.symm.trans row4)
  let clean := Rseq.clear {{task with threadOrder := 0} with robustHead := 0, clearChildTid := 0}
  have regs := row_rseq h4.facts.tasks hit4
  have h5 : HandlerState child c5.kernel := by
    rw [eq5]
    exact h4.setTask hit4 clean (by simp only [rowView, clean, Rseq.clear, regs.1, regs.2]; rfl) rfl rfl
  have old5 : Rows c5.kernel := by
    rw [eq5]
    exact transport old4 (InitSame.setTask_other _ off _ (by rw [hit4]; rfl))
  have sel5 : c5.kernel.current = some tid' := by rw [eq5]; exact sel4
  have row5 : c5.kernel.task? tid' = some clean := by rw [eq5,task?_setTask,ite_eq_left rfl]
  have net5 : OnlyVsockSockets c5.kernel := by rw [eq5]; exact fun id sock hit => net4 id sock hit
  cases work with
  | killed file _ => exact fatal old5 sel5 row5 off ran
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed,c6,asked,ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact fatal (same6 ▸ old5) (same6 ▸ sel5) (same6 ▸ row5) off ran
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ran
      have ran := Transfers.run_get_bind ran
      obtain ⟨files,c7,gotTable,ran⟩ := run_bind_ok ran
      rw [(Transfers.run_getFileTable gotTable).1] at ran
      obtain ⟨proc,c8,gotProc,ran⟩ := run_bind_ok ran
      have same8 := reads_getProcess gotProc
      obtain ⟨cur9,c9,gotCur,ran⟩ := run_bind_ok ran
      have at9 := (run_getCurrentTask gotCur).2
      obtain ⟨uc10,c10,liftedc10,ran⟩ := run_bind_ok ran
      have released := KernelData.releaseDepartedE_of_ok (run_liftM_gap_ok liftedc10).1
      obtain ⟨_,c10',setRunc10,tailc10⟩ := run_bind_ok ran
      rw [setReleased_run] at setRunc10
      cases setRunc10
      cases tailc10
      have row6 : c6.kernel.task? tid' = some clean := same6 ▸ row5
      have sel6 : c6.kernel.current = some tid' := same6 ▸ sel5
      rw [same8] at at9
      simp only [KernelData.currentTask?,sel6,Option.bind_some,row6,Option.some.injEq] at at9
      subst cur9
      have was := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExecComplete ProvableZdr.Gate.Proof.Procs.ExecCall.group_read) gotProc
      simp only [KernelData.currentProcess?,KernelData.currentTask?,sel6,Option.bind_some,row6] at was
      have finish {built u : KernelData} {departed : Task} {es}
          (rel : built.releaseDepartedE [departed] = .ok (u, es))
          (held : HandlerState child built) (sockets : OnlyVsockSockets built)
          (taskRow : built.task? pid1 = c6.kernel.task? pid1)
          (groupRow : built.process? .namespaceInit = c6.kernel.process? .namespaceInit) : Rows u := by
        obtain ⟨post, _, tables, groups⟩ := Departed.release_frame held sockets rel
        apply afterChild (same6 ▸ old5 : Rows c6.kernel) post
        · simpa only [KernelData.task?, tables] using taskRow
        · simpa only [KernelData.process?, groups] using groupRow
      apply finish released
      · exact ExecCall.installed (same6 ▸ h5) off row6 ph was sel6 rfl rfl
          ⟨⟨rfl,rfl,id,id⟩,rfl,rfl⟩ rfl rfl rfl rfl rfl (Files.after_exec_actions {} _)
          _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · exact fun id sock hit => net5 id sock (same6 ▸ hit)
      · simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
          tid_compare_eq, ite_eq_right off]
      · letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
        simp [KernelData.process?, Std.TreeMap.getElem?_insert, clean, other]

private structure Checked (_ : Outcome) (k : KernelData) : Prop where
  rows : Rows k

set_option maxHeartbeats 3200000 in
private theorem execute {k : KernelData} {tid task raw entry child} (old : Rows k) (h : HandlerState child k)
    (net : OnlyVsockSockets k) (current : k.current = some tid) (found : k.task? tid = some task)
    (phase : task.phase = .syscall entry) (off : tid ≠ pid1) :
    Outcomes (fun g => g = k) Checked (Execve.execute raw) := by
  let cleared := k.setTask tid (LinuxLemmas.Execve.limitCleared task)
  let refreshed := k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  have h1 : HandlerState child refreshed := h.setTask found _ (by
    obtain ⟨_,flag⟩ := row_rseq h.facts.tasks found
    change rowView (Rseq.scheduleRefresh task) = _
    unfold rowView Rseq.scheduleRefresh
    simp only [flag]; cases task.rseq <;> rfl) rfl rfl
  have h1L : HandlerState child cleared := h.setTask found _ rfl rfl rfl
  have old1 : Rows refreshed := transport old (InitSame.setTask_other _ off _ (by rw [found]; rfl))
  have old1L : Rows cleared := transport old (InitSame.setTask_other _ off _ (by rw [found]; rfl))
  have ret0 (v) : ∀ g, g = k → Checked (.returns v) g := fun _ eq => ⟨eq ▸ old⟩
  have ret1 (v) : ∀ g, g = refreshed → Checked (.returns v) g := fun _ eq => ⟨eq ▸ old1⟩
  have retL (_ : task.credentials.processLimitFlag = .possible) (v) : ∀ g, g = cleared → Checked (.returns v) g := fun _ eq => ⟨eq ▸ old1L⟩
  have task0 : ∀ g, g = k → g.currentTask? = some task := by
    rintro g rfl; simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = refreshed → g.current = some tid := by rintro g rfl; exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = refreshed) Checked (Execve.complete work) := by
    intro ctx last out same run
    have row : refreshed.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      simp only [refreshed, task?_setTask, ite_true]
    apply Checked.mk
    exact complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ old1) (same ▸ h1) (by rw [same]; exact fun id sock hit => net id sock hit)
      (current1 _ same) (same ▸ row) phase off run
  have peersEmpty : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [ExitGroupCall.members h.facts.leaders found]; simp
  intro ctx last out same run
  exact Outcomes.execute (raw := raw) current found peersEmpty ret0 retL ret1 leaf same run

theorem dispatchExec {s : KernelState} {answers tid r} (mi : MachineInv s)
    (c : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber c.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) = .ok r) : Rows r.kernel := by
  obtain ⟨child, facts⟩ := mi.procs
  obtain ⟨cur,found,ph⟩ := pendingSyscall_lookup c
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found ph
    have listed := regs.1.allowed
    rw [nr] at listed; exact absurd listed (by decide)
  rw [nr] at ran
  apply dispatch (handler := fun a => growingStacks (Execve.execute a)) rfl _ ran
  intro out mid body
  refine retry_exit (P := fun k => Rows k ∧ HandlerState child k ∧ OnlyVsockSockets k ∧ k.current = some tid ∧ k.task? tid = some c.task)
    (Q := fun _ => Rows) (fun k id addr n perm kind h => ⟨grow h.1 .., h.2.1.grow .., ?_⟩)
    (fun h one => (execute h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 ph off rfl one).rows)
    ⟨initial mi, .of_machine mi facts, mi.sockets, cur, found⟩ body
  unfold StackGrowth.grow
  split <;> exact h.2.2
end ExecRows

/-- Fork installs a new leader. Exec and exit may replace or retire the selected child. -/
theorem forkExecOrExit {s : KernelState} {answers tid r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (number : (Engine.syscallNumber call.entry.context).toNat ∈ [57,59,231])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    InitFacts r.kernel ∧ Procs.TaskLeaders r.kernel := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at number
  rcases number with f | e | x
  · exact fork mi call (BitVec.eq_of_toNat_eq f) ran
  · exact ExecRows.dispatchExec mi call (BitVec.eq_of_toNat_eq e) ran
  · exact exitGroup mi call (BitVec.eq_of_toNat_eq x) ran

private theorem prepareInitWrite {ctx : Context} {t : Task} (signal : Nat)
    (kind : signal = Signal.SIGPIPE ∨ signal = Signal.SIGXFSZ) (old : Rows ctx.kernel)
    (actions : Files.defaultActions ctx.kernel) (selected : ctx.kernel.current = some pid1)
    (row : ctx.kernel.task? pid1 = some t) :
    (SendSignal.prepare pid1 t signal Signal.SI_USER).run ctx = .ok (.dropped 0, ctx) := by
  obtain ⟨q, found, grp, idle, _⟩ := old.1.process.task
  have equal : t = q := Option.some.inj (row.symm.trans found)
  subst t
  obtain ⟨p, group, _⟩ := old.1.process.group
  have task : ctx.kernel.currentTask? = some q := by simp [KernelData.currentTask?, selected, found]
  have proc : ctx.kernel.currentProcess? = some p := by simp [KernelData.currentProcess?, task, grp, group]
  have mask := (old.1.quiet.task q found).2.2
  have disposition := actions _ _ group signal
  have actionRun : (SendSignal.action p signal).run ctx = .ok (p.action signal,ctx) := by
    rcases kind with rfl | rfl <;> rfl
  have discard : (SendSignal.discardInitStop q.process signal).run ctx = .ok (false,ctx) := by
    rcases kind with rfl | rfl <;> rfl
  have unblocked : Signal.member q.blockedSignals signal = false := by
    rw [mask]; rcases kind with rfl | rfl <;> rfl
  have ignored : (SendSignal.ignored ctx.kernel q.process false (p.action signal) signal).run ctx =
      .ok (true, ctx) := by
    rw [grp]
    rcases kind with rfl | rfl <;> rcases disposition with df | ig <;>
      simp [SendSignal.ignored, old.1.process.unkillable, Signal.Action.ignores, *, Signal.SIG_IGN, Signal.SIG_DFL] <;> rfl
  have cur : getCurrentTask.run ctx = .ok (q,ctx) := by simp [getCurrentTask, StateT.run_bind, task]; rfl
  have getP : getProcess.run ctx = .ok (p,ctx) := by simp [getProcess, StateT.run_bind, proc]; rfl
  simp only [SendSignal.prepare, StateT.run_bind, StateT.run_get, pure_bind, cur, getP, Contracts.Wire.ok_bind,
    idle, Option.isSome_none, Bool.false_eq_true, ite_false, discard, actionRun, unblocked, ignored, ite_true]
  rfl

/-- A write sends SIGPIPE to its caller. Init ignores it. On a child the kernel may
queue the signal or commit a fatal exit for that child's thread group. -/
theorem sigpipe {ctx last : Context} {tid t out} (old : Rows ctx.kernel)
    (actions : Files.defaultActions ctx.kernel) (selected : ctx.kernel.current = some tid)
    (row : ctx.kernel.task? tid = some t)
    (ran : (Tkill.send tid t Signal.SIGPIPE Signal.SI_USER).run ctx = .ok (out,last)) : Rows last.kernel := by
  unfold Tkill.send at ran
  obtain ⟨del, mid, prep, tail⟩ := run_bind_ok ran
  by_cases parent : tid = pid1
  · subst tid
    rw [prepareInitWrite _ (.inl rfl) old actions selected row] at prep
    cases prep; cases tail; exact old
  have same := io_prepare_kernel (Or.inl rfl) tid t Signal.SI_USER ctx mid del prep
  have held : Rows mid.kernel := same.symm ▸ old
  cases del with
  | dropped v => cases tail; exact held
  | queued info =>
    obtain ⟨_, _, queue, done_⟩ := run_bind_ok tail
    cases done_; cases queue
    exact transport held (InitSame.modifyTask_other _ parent _ (fun _ => rfl))
  | fatal =>
    obtain ⟨caller, _, get, body⟩ := run_bind_ok tail
    obtain ⟨rfl, hit⟩ := run_getCurrentTask get
    have eq : t = caller := by simpa [KernelData.currentTask?, same, selected, row] using hit
    subst caller
    have other : t.process ≠ .namespaceInit := fun eq => parent (congrArg ProcessId.leaderTid
      ((old.2 tid t row).symm.trans eq))
    obtain ⟨initTask, initAt, group, _⟩ := held.1.process.task
    exact transport held (InitSame.fatal_child ⟨_, initAt, group⟩ other body)

end Handler

/-- The machine invariant rules out a task awaiting completion of an `execve`. -/
theorem replyExec {h s w answers t task r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (current : s.external.current = some t)
    (found : s.external.task? t = some task) (phase : task.phase = .exec)
    (ran : Syscalls.runOutcome s.external answers Syscalls.finishExec (Engine.cpuInfo P) = .ok r) :
    InitReply r := by
  exact (ChildCases.noExecPhase mi found phase).elim

open LinuxUser.Syscalls in
/-- The optional child-TID store and its stack-growth retries change only memory fields. -/
private theorem startMemory {k : KernelData} {address answers cpu result}
    (ran : Syscalls.run k answers (Clone.start address) cpu = .ok result) :
    Procs.MemoryFrame k result.kernel := by
  obtain ⟨_, last, body, kernel⟩ := Resume.run_value ran
  rw [kernel]
  unfold Clone.start at body
  apply Installs.retry_fields (P := Procs.MemoryFrame k) (Q := Procs.MemoryFrame k)
    _ _ (.refl _) body
  · intro g id start count perm kind prior
    apply prior.trans
    unfold StackGrowth.grow
    split
    · exact .refl _
    · exact (Procs.MemoryFrame.fresh ..).trans (Procs.MemoryFrame.modifySpace ..)
  · intro ctx last value prior accepted
    obtain ⟨_, _, got, tail⟩ := run_bind_ok accepted
    obtain ⟨rfl, _⟩ := run_getCurrent got
    split at tail
    · obtain ⟨_, _, store, finish⟩ := run_bind_ok tail
      cases finish
      exact prior.trans (Procs.MemoryFrame.scalar (n := 4) store)
    · cases tail
      exact prior

/-- Reply leaf, the first return of a cloned thread (`Syscalls.Clone.start`). -/
theorem replyStart {h s w answers t task context address result}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (phase : task.phase = .starting context address)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start address) (Engine.cpuInfo P) =
      .ok result) :
    InitReply ⟨.returns 0,
      result.kernel.modifyTask t fun task => {task with phase := .user}, result.events⟩ := by
  have memory := startMemory ran
  generalize eq : result.kernel = k at memory ⊢
  cases memory with
  | update spaces backing time keys =>
    let k := {s.external with spaces, backing, time}
    have start := InitSame.modifyTask k t (fun task => {task with phase := .user})
      (fun _ => rfl) (fun _ settled => settled.move .user trivial)
    have same := (InitSame.same (k := s.external) (u := k)).trans start
    refine ⟨same.facts (init mi.pid1), mi.defaultActions, ?_, fun _ _ => nofun⟩
    obtain ⟨_, procs⟩ := mi.procs
    intro id new row
    have groups := same.procs id
    rw [row] at groups
    obtain ⟨old, found, group⟩ := Option.map_eq_some_iff.mp groups.symm
    exact group.symm.trans (procs.leaders id old found)

/-! ### Resuming a blocked task

While a wait handler runs, keep the signal dispositions needed for SIGPIPE and the socket
protocols needed for file release alongside the four PID 1 facts. -/

namespace ResumeFacts
open Walk LinuxUser.Syscalls.Socket
open Files.WriteActions (KernelKeeps)

/-- The initial transfer and its retry preserve these Walk.task, signal, and socket facts. -/
private abbrev State (k : KernelData) := Handler.Rows k ∧ Files.defaultActions k ∧ OnlyVsockSockets k
private abbrev Keeps {α : Type} (op : SysM α) := Files.WriteActions.KernelKeeps State op

private theorem same {k u : KernelData} (old : State k) (frame : InitSame k u)
    (groups : u.processes = k.processes := by rfl) (sockets : u.sockets = k.sockets := by rfl) : State u :=
  ⟨Handler.transport old.1 frame,
    fun id p hit => old.2.1 id p (by simpa only [KernelData.process?, groups] using hit),
    fun id sock hit => old.2.2 id sock (by simpa only [KernelData.socket?, sockets] using hit)⟩

private theorem memory {k u : KernelData} (h : State k) (m : MemoryFrame k u) : State u := by
  cases m
  exact same h InitSame.same

private theorem block (w : Wait) : Keeps (Syscalls.block w) := by
  intro c last out h ran
  refine ⟨Handler.blocked h.1 ran, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact h.2

private theorem selfSignal {α : Type} (f : Outcome → SysM α) (tail : ∀ out, Keeps (f out)) :
    Keeps (getCurrent >>= fun tid => getCurrentTask >>= fun t =>
      Tkill.send tid t Signal.SIGPIPE Signal.SI_USER >>= f) := by
  intro c last v h ran
  obtain ⟨tid, cid, readId, body⟩ := run_bind_ok ran
  obtain ⟨sameId, cur⟩ := run_getCurrent readId
  subst cid
  obtain ⟨t, ct, readTask, sendBody⟩ := run_bind_ok body
  obtain ⟨sameTask, hit⟩ := run_getCurrentTask readTask
  subst ct
  obtain ⟨out, mid, sent, done_⟩ := run_bind_ok sendBody
  have row : c.kernel.task? tid = some t := by simpa [KernelData.currentTask?, cur] using hit
  have ready := Files.DeliveryReady.of_process h.1.1.process h.2.1
  obtain ⟨after, sockets⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.VsockSendProtocols
    ProvableZdr.Gate.Proof.Resume.ReadyProtocols.signal) tid t ready h.2.2 sent
  exact tail out ⟨Handler.sigpipe h.1 h.2.1 cur row sent, after.actions, sockets⟩ done_

private theorem read {α : Type} {op : SysM α} (onlyReads : Reads op) : Keeps op :=
  fun h ran => onlyReads ran ▸ h

private theorem listLoop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x b, Keeps (f x b)) : Keeps (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

private theorem rangeLoop {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i b, Keeps (f i b)) : Keeps (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact listLoop _ _ _ each

local macro "resume_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Files.WriteActions.KernelKeeps.getState
  | with_reducible exact Files.WriteActions.KernelKeeps.answer
  | with_reducible exact Files.WriteActions.KernelKeeps.task
  | with_reducible exact read Reads.space
  | with_reducible apply Files.WriteActions.KernelKeeps.succeeds
  | with_reducible apply read (Reads.errors _)
  | with_reducible apply Files.WriteActions.KernelKeeps.access
  | with_reducible apply ResumeFacts.block
  | with_reducible refine selfSignal _ (fun _ => ?_)
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine listLoop _ _ _ (fun _ _ => ?_)
  | with_reducible refine rangeLoop _ _ _ (fun _ _ => ?_)
  | split)

local macro "unfold_io " name:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore name.getId.eraseMacroScopes.getPrefix name.getId.eraseMacroScopes)))

/-- The copy primitive (lean-x86) stores into user memory only. -/
private theorem ended (a : BitVec 64) (bs : List UInt8) (n : Nat) (full : Bool) :
    Keeps (writeUserBytesEnd a bs n full) :=
  fun h ran => memory h (Procs.MemoryFrame.writeEnd ran)

private theorem scatter (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Keeps (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | resume_walk

private theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Keeps (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' resume_walk

private theorem socketHeld (file : OpenFileId) : Keeps
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  apply read
  unfold_io LinuxUser.Syscalls.Socket.Vsock.held
  unfold heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

private theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) : Keeps
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  intro c last v h ran
  have protocols := Files.PreservesProtocols.setState id st h.2.2 ran
  cases ran
  exact ⟨Handler.transport h.1 InitSame.same, h.2.1, protocols⟩

private theorem socketWait (it : SocketTransfer) (w : VsockWait) : Keeps
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it w) := by
  unfold_io LinuxUser.Syscalls.Socket.Vsock.waitFor
  repeat' resume_walk

private theorem connect (fd : OpenFileId) (intr : Bool) : Keeps (Vsock.resumeConnect fd intr) := by
  unfold Vsock.resumeConnect
  repeat' first | with_reducible apply socketHeld | with_reducible apply setVsock | resume_walk

private theorem vsockReceive (it : SocketTransfer) (resuming : Bool) : Keeps (Vsock.receive it resuming) := by
  have count : Keeps readCount := by unfold readCount; repeat' resume_walk
  unfold Vsock.receive
  repeat' first | with_reducible apply socketHeld | with_reducible apply socketWait
                  | with_reducible apply setVsock | with_reducible exact count
                  | with_reducible apply scatter | resume_walk

private theorem receive (it : SocketTransfer) (intr : Bool) : Keeps (Vsock.resumeTransfer it false intr) := by
  unfold Vsock.resumeTransfer
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible apply vsockReceive | with_reducible apply socketHeld | resume_walk

private theorem vsockSend (it : SocketTransfer) : Keeps (Vsock.send it) := by
  have broken (n flags) : Keeps (Stream.brokenPipe n flags) := by
    unfold Stream.brokenPipe
    repeat' resume_walk
  have dropped {α : Type} {op : SysM α} (keeps : Keeps op) : Keeps (discard op) :=
    show Keeps (op >>= fun _ => pure PUnit.unit) from
      Files.WriteActions.KernelKeeps.seq keeps (fun _ => Files.WriteActions.KernelKeeps.ret _)
  have peek (m) : Keeps (peekAnswers m) := by unfold peekAnswers; repeat' resume_walk
  have gather (bs n) : Keeps (Message.gather bs n) := by
    unfold Message.gather
    repeat' first | with_reducible apply readBuffers | with_reducible exact peek _
                  | with_reducible apply dropped | resume_walk
  have emit (id output) : Keeps (Network.emit id output) := by rintro _ _ _ h ⟨⟩; exact h
  unfold Vsock.send
  repeat' first | with_reducible apply socketHeld
                  | with_reducible apply broken | with_reducible apply gather | with_reducible apply emit
                  | with_reducible apply setVsock | with_reducible apply socketWait | resume_walk

private theorem send (it : SocketTransfer) (intr : Bool) : Keeps (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible apply vsockSend | resume_walk

private theorem getPipe (fd : OpenFileId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) fd) := by
  unfold_io LinuxUser.Syscalls.Pipe.getPipe
  repeat' resume_walk

private theorem pipeOf (id : PipeId) : Keeps ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  unfold_io LinuxUser.Syscalls.Pipe.pipeOf
  repeat' resume_walk

private theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) :
    Keeps ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro _ _ _ h ⟨⟩
  exact ⟨Handler.transport h.1 InitSame.same, h.2⟩

private theorem notifyReaders (id : PipeId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ h ⟨⟩
  exact ⟨Handler.unchangedTables h.1 (VM.noKvm_mapEpolls h.1.1.noKvm _), h.2⟩

private theorem notifyWriters (id : PipeId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ h ⟨⟩
  exact ⟨Handler.unchangedTables h.1 (VM.noKvm_mapEpolls h.1.1.noKvm _), h.2⟩

private theorem notifyWrite (id : PipeId) (first : Bool) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  unfold_io LinuxUser.Syscalls.Pipe.notifyAfterWrite
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | resume_walk

/-- The pipe passes (lean-x86): the reply's count, its bound, a discarded copy,
and the write pass's failure choice. -/
private theorem pipeCount : Keeps readCount := by unfold readCount; repeat' resume_walk

private theorem pipeDrop {α : Type} {op : SysM α} (keeps : Keeps op) : Keeps (discard op) := by
  show Keeps (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | resume_walk

private theorem pipeOfCount (available n : Nat) : Keeps (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' resume_walk

private theorem pipePeek (n : Nat) : Keeps (peekAnswers n) := by unfold peekAnswers; repeat' resume_walk

private theorem pipeWriteChoice (chunks : Nat) : Keeps (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | resume_walk

private theorem readPass (f opened id bs n first) : Keeps ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) f opened id bs n first) := by
  unfold_io LinuxUser.Syscalls.Pipe.readPass
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible exact pipeCount
    | with_reducible apply pipeDrop
    | with_reducible apply pipeOfCount
    | with_reducible apply scatter
    | with_reducible apply setPipe
    | with_reducible apply notifyReaders
    | with_reducible apply notifyWriters
    | resume_walk

set_option maxHeartbeats 1800000 in
private theorem writePass (f opened id bs n written first) :
    Keeps ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) f opened id bs n written first) := by
  have discardAnswer : Keeps (discard readAnswer) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ old ran
    cases answers <;> cases ran; exact old
  unfold_io LinuxUser.Syscalls.Pipe.writePass
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible apply setPipe
    | with_reducible apply notifyReaders
    | with_reducible apply notifyWrite
    | with_reducible exact discardAnswer
    | with_reducible apply pipeWriteChoice
    | with_reducible apply readBuffers
    | resume_walk

private theorem pipeRead (fd : OpenFileId) (bs : List UserBuffer) (n : Nat) : Keeps (Pipe.resumeRead fd bs n) := by
  unfold Pipe.resumeRead
  repeat' first | with_reducible apply getPipe | with_reducible apply readPass | resume_walk

private theorem pipeWrite (fd : OpenFileId) (bs : List UserBuffer) (n written : Nat) :
    Keeps (Pipe.resumeWrite fd bs n written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply writePass | resume_walk

private theorem waitBody {c last : Context} {target status usage out}
    (h : State c.kernel) (ran : (Wait4.resume target status usage).run c = .ok (out, last)) :
    InitFacts last.kernel ∧ OnlyVsockSockets last.kernel := by
  obtain ⟨rows, sockets⟩ := Handler.waitScan h.1 (WaitCall.scan ran)
  exact ⟨rows.1, fun id sock hit => h.2.2 id sock (by simpa only [KernelData.socket?, sockets] using hit)⟩

private theorem waitAction {tid t e wait op} {c mid : Context} {out}
    (gate : GateWait wait) (chosen : Resume.ChosenBody tid t e wait op) (h : State c.kernel)
    (ran : op.run c = .ok (out, mid)) : InitFacts mid.kernel ∧ OnlyVsockSockets mid.kernel := by
  have io {op : SysM Outcome} (keeps : Keeps op) (run : op.run c = .ok (out,mid)) :
      InitFacts mid.kernel ∧ OnlyVsockSockets mid.kernel :=
    And.intro (keeps h run).1.1 (keeps h run).2.2
  cases wait <;> try exact False.elim gate
  case pause => cases chosen <;> rename_i eq <;> cases eq <;> cases ran <;> exact ⟨h.1.1,h.2.2⟩
  case sleep timer =>
    obtain ⟨_, _, m⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessResume
      ProvableZdr.Gate.Proof.Procs.sleep_body) chosen ran
    exact ⟨(memory h m).1.1, (memory h m).2.2⟩
  case child =>
    cases chosen with
    | signal eq => cases eq
    | interrupt eq => cases eq; cases ran; exact ⟨h.1.1,h.2.2⟩
    | retry eq => cases eq; exact waitBody h ran
  case pipeRead | pipeReadv =>
    cases chosen with
    | signal eq => cases eq
    | interrupt eq =>
      cases eq
      apply io _ ran
      unfold Pipe.interruptRead
      repeat' first | with_reducible apply getPipe | with_reducible apply pipeOf | resume_walk
    | retry eq => cases eq; exact io (pipeRead _ _ _) ran
  case pipeWrite | pipeWritev =>
    cases chosen with
    | signal eq => cases eq
    | interrupt eq =>
      cases eq
      apply io _ ran
      unfold Pipe.interruptWrite
      repeat' first | with_reducible apply getPipe | with_reducible apply pipeOf
                    | with_reducible apply notifyWrite | resume_walk
    | retry eq => cases eq; exact io (pipeWrite _ _ _ _) ran
  case socket w =>
    cases w <;> try exact False.elim gate
    rename_i w
    cases w <;> cases chosen <;> rename_i eq <;> cases eq <;>
      first | exact io (connect _ _) ran | exact io (send _ _) ran | exact io (receive _ _) ran

private theorem release {k u : KernelData} {fds es} (h : InitFacts k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseOpenFilesChecked fds = .ok (u, es)) : InitFacts u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ran
  refine (KernelData.releaseFold_rec (fun g => InitFacts g ∧ OnlyVsockSockets g) ⟨h, sockets⟩
    (fun g file v held gap e => ?_) fold).1
  subst e
  have one : g.releaseOpenFileCheckedE file =
      .ok (g.releaseOpenFile file, KernelData.releaseOutputs g (g.releaseOpenFile file)) := by
    rw [KernelData.releaseOpenFileCheckedE_of_gap gap]; rfl
  exact ⟨releaseOne held.1 held.2 one, (Files.release_open_survivors held.2 one).protocols held.2⟩

/-- The returned Walk.task can park or save a restart code. The saved-phase frame excludes a
new interrupted phase for PID 1, including after the wait releases its file references. -/
private theorem traced {k u : KernelData} {tid t e w} (h : State k)
    (found : k.task? tid = some t) (gate : GateWait w) (saved : Coverage.Pid1Kept k u)
    (trace : Resume.RetryTrace k u tid t e w) : InitFacts u := by
  cases trace with
  | @intro op c mid out committed es pick src run rec released =>
    have start : Handler.Rows (Resume.started k tid t e) := Handler.transport h.1 ((InitSame.current k (some tid)).setTask {t with phase := .syscall e} found rfl
      (fun old => old.move _ trivial))
    have inputs : State c.kernel := src ▸ ⟨start, h.2.1, h.2.2⟩
    obtain ⟨acted, net⟩ := waitAction gate pick inputs run
    let final := {committed with current := Resume.restoredSelection k committed out}
    have sockets : OnlyVsockSockets final := by cases rec <;> exact net
    have rows := Resume.releaseMany (.inl sockets) released
    have post : InitFacts committed := by
      cases rec with
      | blocked | exits => exact acted
      | returns id task value current row =>
        by_cases same : id = pid1
        · subst id
          have hit : u.task? pid1 = some (Resume.returnedTask task e w value) := by
            change u.tasks.get? _ = _
            rw [rows.tasks]
            change (mid.kernel.setTask pid1 _).task? pid1 = _
            simp only [task?_setTask, ite_true, eq_self]
          obtain ⟨prior, priorRow, frame⟩ := saved _ hit
          have good := (h.1.1.settled _ priorRow).phase
          have normal : Errno.restartCode? value = none := by
            cases restart : Errno.restartCode? value with
            | none => rfl
            | some code =>
              change Coverage.PhaseKept prior.phase (Resume.returnedTask task e w value).phase at frame
              simp only [Resume.returnedTask, restart, Coverage.PhaseKept] at frame
              simp [frame, GoodPhase] at good
          exact ((InitSame.refl _).setTask (Resume.returnedTask task e w value) row rfl
            (fun old => ⟨old.rseq, old.notify, by simp [Resume.returnedTask, normal, GoodPhase]⟩)).facts acted
        · exact (InitSame.setTask_other _ same (Resume.returnedTask task e w value)
            (by rw [row]; rfl)).facts acted
    exact release ((InitSame.current _ _).facts post) sockets released

private theorem run {k : KernelData} {tid answers cpu result} (initial : State k) (waits : GateWaits k)
    (notFork : ∀ t entry w, k.task? pid1 = some t → t.phase = .blocked entry w →
      (Engine.syscallNumber entry.context).toNat ≠ 57)
    (ran : Syscalls.run k answers (Syscalls.resume tid) cpu = .ok result) : InitFacts result.kernel := by
  obtain ⟨_, last, body, kernel⟩ := Resume.run_value ran
  rw [kernel]
  apply Installs.retry_fields (P := fun g => State g ∧ g.tasks = k.tasks) (Q := InitFacts)
    (fun g id start n perm kind h => ?_) (fun {ctx last v} h action => ?_) ⟨initial, rfl⟩ body
  · unfold StackGrowth.grow
    split <;> exact ⟨same h.1 InitSame.same, h.2⟩
  · unfold withDriverReleaseOnCompletion at action
    have tail := Transfers.run_get_bind action
    split at tail
    rotate_left
    · cases tail
    obtain ⟨_, mid, step, finish⟩ := run_bind_ok tail
    have ready := Files.DeliveryReady.of_process h.1.1.1.process h.1.2.1
    have kinds := waits.of_tasks h.2
    obtain ⟨t, e, w, row, blocked, _, resumed, trace⟩ := Resume.resumeStep_trace ready h.1.2.2 (kinds tid) step
    have saved := resumed.saved blocked (by
      rintro rfl
      exact ⟨h.1.1.1.quiet.not_pending row, notFork t e w (by simpa only [KernelData.task?, h.2] using row) blocked⟩)
    have done_ := traced h.1 row (kinds tid _ _ _ row blocked) saved trace
    have finish := Transfers.run_get_bind finish
    split at finish
    · obtain ⟨_, _, sweep, rest⟩ := run_bind_ok finish
      cases rest
      change Kvm.releaseUnheld _ mid = .ok (_, _) at sweep
      rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ done_.noKvm.allKvmReferenced] at sweep
      cases sweep
      exact done_
    · cases finish; exact done_

namespace TransferRows
open LinuxUser.Syscalls.Files

private theorem fileSize : Keeps SendSignal.sendFileSizeSignal := by
  intro c last out old ran
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨id, c1, cur, r1⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨eq1, sel⟩ := run_getCurrent cur
  subst c1
  obtain ⟨t, c2, task, r2⟩ := run_bind_ok (a := getCurrentTask) r1
  obtain ⟨eq2, hit⟩ := run_getCurrentTask task
  subst c2
  have row : c.kernel.task? id = some t := by simpa [KernelData.currentTask?,sel] using hit
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok (a := SendSignal.prepare id t Signal.SIGXFSZ Signal.SI_USER) r2
  by_cases parent : id = pid1
  · subst id
    rw [Handler.prepareInitWrite _ (.inr rfl) old.1 old.2.1 sel row] at prep
    cases prep; cases tail; exact old
  have eq := io_prepare_kernel (Or.inr rfl) id t Signal.SI_USER _ _ _ prep
  have prior : State mid.kernel := eq.symm ▸ old
  cases delivery with
  | dropped | fatal => cases tail; exact prior
  | queued info =>
    cases tail
    exact same prior (InitSame.modifyTask_other _ parent _ (fun _ => rfl))

private theorem readIterator (f opened id bs n) : Keeps ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) f opened id bs n) := by
  unfold_io LinuxUser.Syscalls.Pipe.readIterator
  repeat' first | with_reducible apply readPass | with_reducible apply pipeOf | resume_walk

private theorem pipeWrite (f opened id addr count) : Keeps (Pipe.write f opened id addr count) := by
  unfold Pipe.write
  repeat' first | with_reducible apply writePass | resume_walk

private theorem pipeVector (f opened id addr count writing) :
    Keeps (Pipe.vector f opened id addr count writing) := by
  unfold Pipe.vector
  repeat' first
    | with_reducible apply ResumeFacts.read (Reads.importIovecs ..)
    | with_reducible apply writePass
    | with_reducible apply readIterator
    | resume_walk

private theorem offset {k : KernelData} (old : State k) (id file pos)
    (safe : ∀ obj, file.target ≠ .driver (.kvm obj)) : State (k.setOpenFileOffset id file pos) :=
  ⟨Handler.unchangedTables old.1 (VM.noKvm_setOpenFileOffset old.1.1.noKvm id file pos safe), old.2⟩

private theorem fill {k : KernelData} (old : State k) (file indices) : State (k.fillHoles file indices) := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := State) _ _ old
  intro u ih i _
  repeat' first | exact ih | exact same ih InitSame.same | split

private theorem sync {k : KernelData} (old : State k) (file) : State (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact old
  · split
    · exact same (fill old file _) InitSame.same
    · exact fill old file _

private theorem written {k : KernelData} (old : State k) (file pos bytes cred) :
    State ((k.writeFile file pos bytes).removeFilePrivileges file cred) := by
  apply same (k := k.writeFile file pos bytes) _ InitSame.same
  unfold KernelData.writeFile
  repeat' first | exact old | exact same old InitSame.same | exact sync (same old InitSame.same) _ | split

private theorem stripped {k : KernelData} (old : State k) (file cred) :
    State (k.removeFilePrivileges file cred) := same old InitSame.same

private theorem writeEffect {k table} (old : State k) (c : Write.FileTarget.Context k table)
    (choice : Write.FileTarget.Choice k c) : State (Write.effect k (.file c) choice).kernel := by
  unfold Write.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact old
    | exact stripped old ..
    | exact offset (written old ..) _ _ _ (old.1.1.noKvm.files _ _ c.openFilePresent)
    | exact written old ..
    | split

private theorem writeFile {k table} (old : State k) (d : DescriptorContext k table) (space buf count) :
    Keeps (Write.executeFile d space buf count) := by
  intro c last out h ran
  obtain ⟨_, _, post⟩ := Files.WriteActions.file_kernel_result (post := fun _ => State)
    d space buf count fileSize (fun _ _ kept => kept) (fun _ _ cred => stripped old _ cred)
    (fun ctx _ _ choice => writeEffect old ctx choice) h ran
  exact post

private theorem iovecs (a : AddressSpace.Access) (bs : List Iovec) (n : Nat) : Keeps (checkIovecsAccess a bs n) := by
  induction bs generalizing n with
  | nil => exact KernelKeeps.ret _
  | cons b bs ih =>
    cases n with
    | zero => exact KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply ih | resume_walk

private theorem writevEffect {k table} (old : State k) (c : Writev.FileTarget.Context k table)
    (choice : Writev.FileTarget.Choice k c) : State (Writev.effect k (.file c) choice).kernel := by
  unfold Writev.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact old
    | exact stripped old ..
    | exact offset (written old ..) _ _ _ (old.1.1.noKvm.files _ _ c.openFilePresent)
    | exact written old ..
    | split

private theorem refusal {k} (old : State k) (call md cred file opened lim seals size pos n follows)
    (check : Nat → SysM Unit) (reads : ∀ i, Keeps (check i)) :
    Keeps (writeRefusal? k call md cred file opened lim seals size pos n follows check) := by
  unfold writeRefusal?
  repeat' first
    | (apply KernelKeeps.effect; exact stripped old _ _)
    | with_reducible exact reads _
    | with_reducible apply KernelKeeps.holds
    | with_reducible apply KernelKeeps.before_seal
    | with_reducible apply KernelKeeps.size_refusal_with fileSize
    | resume_walk

private theorem writevChoice {k table} (ctx : Writev.FileTarget.Context k table) :
    Keeps (Writev.Choice.read k (.file ctx)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show Keeps (α := Writev.FileTarget.Choice k ctx) _
  unfold WriteError.read
  repeat' first | with_reducible apply KernelKeeps.holds | resume_walk

/-- lean-x86's O_DIRECT gap only reads the open file. -/
private theorem directGap {k table} (call : String) (file : FileContext k table) :
    Keeps (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer; repeat' resume_walk

/-- lean-x86's immutable-file refusal only reads queued answers. -/
private theorem immutable (call : String) (md : FileMetadata) : Keeps (immutableRefusal? call md) := by
  unfold immutableRefusal? WriteError.read
  repeat' first
    | with_reducible exact ResumeFacts.read Reads.peekAnswer
    | with_reducible apply KernelKeeps.holds
    | resume_walk

private theorem writevFile {k table} (old : State k) (d : DescriptorContext k table) (space addr n) :
    Keeps (Writev.executeFile d space addr n) := by
  unfold Writev.executeFile requireUnsealedWrite WriteIovecKnownContext.refusal?
  repeat' first
    | with_reducible apply directGap
    | with_reducible apply immutable
    | with_reducible exact KernelKeeps.effect (writevEffect old _ _)
    | (with_reducible apply refusal old; intro _; apply iovecs)
    | with_reducible apply writevChoice
    | with_reducible apply KernelKeeps.limit
    | with_reducible apply KernelKeeps.size_refusal_with fileSize
    | with_reducible apply Files.WriteActions.device
    | with_reducible apply ResumeFacts.read (Reads.importIovecs ..)
    | resume_walk

private theorem mapped {α β} (f : α → β) {a : SysM α} (kept : Keeps a) : Keeps (f <$> a) :=
  (privconst% ProvableZdr.Gate.Proof.Files.WriteActionHandler ProvableZdr.Gate.Proof.Files.WriteActions.mapped) f kept

private theorem readChoice (call pos k ctx regular) : Keeps (readTransferChoice call pos k ctx regular) := by
  unfold readTransferChoice
  repeat' resume_walk

private theorem readEffect {k table} (old : State k) (ctx : Read.FileTarget.Context k table)
    (choice : Read.FileTarget.Choice k ctx) : Keeps (Read.effect k (.file ctx) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply KernelKeeps.effect; exact offset (memory old (.copy (by assumption))) _ _ _
        (old.1.1.noKvm.files _ _ ctx.openFilePresent))
    | (apply KernelKeeps.effect; exact memory old (.copy (by assumption)))
    | resume_walk

private theorem readFile {k table} (old : State k) (d : DescriptorContext k table) (space buf count) :
    Keeps (Read.executeFile d space buf count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply directGap
    | with_reducible apply mapped
    | with_reducible apply readEffect old
    | with_reducible apply Files.WriteActions.device
    | with_reducible apply readChoice
    | resume_walk

private theorem readvChoice {k table} (ctx : Readv.Context k table) (regular) :
    Keeps (Readv.Choice.read k ctx regular) := by
  unfold Readv.Choice.read
  repeat' resume_walk

private theorem readvEffect {k table} (old : State k) (ctx : Readv.Context k table)
    (choice : Readv.Choice k ctx) : Keeps (Readv.effect k ctx choice) := by
  unfold Readv.effect
  repeat' first
    | (apply KernelKeeps.effect; exact offset (memory old (.iovecs (by assumption))) _ _ _
        (old.1.1.noKvm.files _ _ ctx.openFilePresent))
    | (apply KernelKeeps.effect; exact memory old (.iovecs (by assumption)))
    | resume_walk

private theorem readvFile {k table} (old : State k) (d : DescriptorContext k table) (space buf count) :
    Keeps (Readv.executeFile d space buf count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply directGap
    | with_reducible apply readvEffect old
    | with_reducible apply ResumeFacts.read (Reads.importIovecs ..)
    | with_reducible apply Files.WriteActions.device
    | with_reducible apply iovecs
    | with_reducible apply readvChoice
    | resume_walk

private theorem socketReceive (it : SocketTransfer) (addressed : Bool) :
    Keeps (Socket.Transfer.receive it addressed) := by
  intro c last out old ran
  unfold Socket.Transfer.receive at ran
  obtain ⟨⟨id,sock⟩, mid, got, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol old.2.2 got
  dsimp only at tail
  try simp only [kind] at tail
  suffices keep : Keeps _ from keep old tail
  repeat' first | with_reducible apply vsockReceive | with_reducible apply ResumeFacts.read (Reads.errors _) | resume_walk

private theorem socketSend (it : SocketTransfer) (addressed : Bool) :
    Keeps (Socket.Transfer.send it addressed) := by
  intro c last out old ran
  unfold Socket.Transfer.send at ran
  obtain ⟨⟨id,sock⟩, mid, got, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol old.2.2 got
  dsimp only at tail
  try simp only [kind] at tail
  suffices keep : Keeps _ from keep old tail
  repeat' first | with_reducible apply vsockSend | with_reducible apply ResumeFacts.read (Reads.errors _) | resume_walk

private theorem socketVector (f flags addr count writing) : Keeps (Socket.Transfer.vector f flags addr count writing) := by
  intro c last out old ran
  unfold Socket.Transfer.vector at ran
  obtain ⟨result, mid, checked, tail⟩ := run_bind_ok ran
  have eq := Reads.importIovecs _ _ checked
  have prior : State mid.kernel := eq ▸ old
  cases result with
  | failed | empty => cases tail; exact prior
  | imported iter =>
    dsimp only at tail
    split at tail
    · exact socketSend _ _ prior tail
    · exact socketReceive _ _ prior tail

private theorem driverRead {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (req : TransferRequest) : Keeps (method req) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact KernelKeeps.ret _

private theorem driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (req : TransferRequest) : Keeps (method req) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact KernelKeeps.ret _

local macro "driver_transfer" : tactic => `(tactic|
  (unfold DriverFile.transferGap at *
   apply (show Keeps _ from ?_) (by assumption) (by assumption)
   repeat' first
     | with_reducible apply driverRead (by assumption)
     | with_reducible apply driverWrite (by assumption)
     | with_reducible apply mapped
     | with_reducible apply ResumeFacts.read (Reads.importIovecs ..)
     | resume_walk))

open Transfers (TransferTarget CallerTargets)

private theorem readTarget {k table} (old : State k) (d : DescriptorContext k table)
    (plain : TransferTarget d.openFile.target) (space : AddressSpace) (buf count : BitVec 64)
    (access : ReadBuffer d buf.toNat count.toNat) :
    Keeps (FileOperations.read d space buf count access) := by
  intro c last out prior ran
  unfold FileOperations.read at ran
  split at ran <;> first
    | exact readFile old d space buf count prior ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact readIterator _ _ _ _ _ prior ran
    | (cases ran; done)
    | skip
  · driver_transfer
  · split at ran
    · cases ran; exact prior
    · exact socketReceive _ _ prior ran

private theorem writeTarget {k table} (old : State k) (d : DescriptorContext k table)
    (plain : TransferTarget d.openFile.target) (space : AddressSpace) (buf count : BitVec 64)
    (access : WriteBuffer d buf.toNat count.toNat) :
    Keeps (FileOperations.write d space buf count access) := by
  intro c last out prior ran
  unfold FileOperations.write at ran
  split at ran <;> first
    | exact writeFile old d space buf count prior ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact pipeWrite _ _ _ _ _ prior ran
    | exact socketSend _ _ prior ran
    | (cases ran; done)
    | skip
  driver_transfer

private theorem readvTarget {k table} (old : State k) (d : DescriptorContext k table) (space buf count) :
    Keeps (FileOperations.readv d space buf count) := by
  intro c last out prior ran
  unfold FileOperations.readv at ran
  split at ran <;> first
    | exact mapped _ (readvFile old d space buf count) prior ran
    | exact pipeVector _ _ _ _ _ _ prior ran
    | exact socketVector _ _ _ _ _ prior ran
    | (cases ran; done)
    | skip
  driver_transfer

private theorem writevTarget {k table} (old : State k) (d : DescriptorContext k table)
    (plain : TransferTarget d.openFile.target) (space : AddressSpace) (buf : BitVec 64) (count : BitVec 32)
    (access : WriteAccess d) :
    Keeps (FileOperations.writev d space buf count access) := by
  intro c last out prior ran
  unfold FileOperations.writev at ran
  split at ran <;> first
    | exact mapped _ (writevFile old d space buf count) prior ran
    | exact (plain.1 _ (by assumption)).elim
    | exact pipeVector _ _ _ _ _ _ prior ran
    | exact socketVector _ _ _ _ _ prior ran
    | (cases ran; done)
    | skip
  driver_transfer

private abbrev Inputs (k : KernelData) := State k ∧ CallerTargets k

private theorem growInputs {k : KernelData} (old : Inputs k) (id addr n perm kind) :
    Inputs (StackGrowth.grow k id addr n perm kind) := by
  refine ⟨?_, old.2.grow id addr n perm kind⟩
  unfold StackGrowth.grow
  split <;> exact same old.1 InitSame.same

private theorem execute {k : KernelData} {nr : BitVec 64} {raw answers cpu r} (old : Inputs k)
    (number : nr.toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Handler.Rows r.kernel := by
  have run (op : RawArguments → SysM Outcome) (n : BitVec 64)
      (which : catalog.lookup n = some (fun a => growingStacks (op a)))
      (body : ∀ {c last : Context} {out}, Inputs c.kernel → (op raw).run c = .ok (out,last) → Handler.Rows last.kernel)
      (one : Syscalls.execute k n raw answers cpu = .ok r) : Handler.Rows r.kernel := by
    apply Handler.dispatch which _ one
    exact fun accepted => Walk.retry_exit (P := Inputs) (Q := fun _ => Handler.Rows)
      (fun _ a b c d e h => growInputs h a b c d e) body old accepted
  simp only [List.mem_cons, List.not_mem_nil, or_false] at number
  rcases number with h | h | h | h <;> first
    | (rw [show nr = 0 from BitVec.eq_of_toNat_eq h] at ran
       apply run (fun a => Read.execute (.decode a)) 0 rfl _ ran)
    | (rw [show nr = 1 from BitVec.eq_of_toNat_eq h] at ran
       apply run (fun a => Write.execute (.decode a)) 1 rfl _ ran)
    | (rw [show nr = 19 from BitVec.eq_of_toNat_eq h] at ran
       apply run (fun a => Readv.execute (.decode a)) 19 rfl _ ran)
    | (rw [show nr = 20 from BitVec.eq_of_toNat_eq h] at ran
       apply run (fun a => Writev.execute (.decode a)) 20 rfl _ ran)
  all_goals
    intro c last out inputs body
    first | unfold Read.execute at body | unfold Write.execute at body
          | unfold Readv.execute at body | unfold Writev.execute at body
    have entry := Transfers.run_get_bind body
    dsimp only at entry
    obtain ⟨table, space, desc, mid, found, eq, tail⟩ := Transfers.front entry
    have prior : Inputs mid.kernel := eq ▸ inputs
    cases desc with
    | none => cases tail; exact prior.1.1
    | some d =>
      dsimp only at tail
      have plain := inputs.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
      obtain ⟨checked, next, check, act⟩ := run_bind_ok tail
      have eq' : next.kernel = mid.kernel := by
        first | exact Transfers.checkedRead _ _ _ _ check | exact Transfers.checkedWrite _ _ _ _ check
              | exact Transfers.checkedReadVector _ _ check | exact Transfers.checkedWriteVector _ _ check
      have nextInputs : Inputs next.kernel := eq' ▸ prior
      cases checked <;> dsimp only at act
      · cases act; exact nextInputs.1.1
      · first
          | exact (readTarget inputs.1 d plain space _ _ _ nextInputs.1 act).1
          | exact (writeTarget inputs.1 d plain space _ _ _ nextInputs.1 act).1
          | exact (readvTarget inputs.1 d space _ _ nextInputs.1 act).1
          | exact (writevTarget inputs.1 d plain space _ _ _ nextInputs.1 act).1

end TransferRows

end ResumeFacts

/-- Scalar and vectored transfers preserve init and the task leaders, including writes
that signal the caller. -/
theorem replyHandler_transfer {h s w answers tid r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call)
    (number : (Engine.syscallNumber call.entry.context).toNat ∈ [0, 1, 19, 20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    InitFacts r.kernel ∧ Procs.TaskLeaders r.kernel := by
  exact ResumeFacts.TransferRows.execute
    ⟨⟨Handler.initial mi, mi.defaultActions, mi.sockets⟩, ChildCases.callerTargets mi call⟩ number ran

/-- Reply leaf, a pending syscall's handler (`Syscalls.execute`), by number: the three facts, the
signal dispositions and the thread-group leaders on the kernel it returns. -/
theorem replyHandler {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t)
    (pending : s.external.pendingSyscall? t = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    InitReply r := by
  let n := (Engine.syscallNumber call.entry.context).toNat
  have census := nrIn_of_mi mi call
  have partition : ∀ j ∈ childReplyNumbers,
      j ∈ [2,3,8,9,10,11,12,16,33,34,41,42,117,119,158,218,228,230,293,302,318] ∨
      j ∈ [0,1,19,20] ∨ j ∈ [61,62] ∨ j ∈ [57,59,231] := by
    decide
  have rows : InitFacts r.kernel ∧ Procs.TaskLeaders r.kernel := by
    rcases partition n census with scalar | transfer | waitKill | proc
    · exact Handler.scalarOrDescriptor inv mi call scalar ran
    · exact replyHandler_transfer inv mi call pending transfer ran
    · exact Handler.waitOrKill inv mi call waitKill ran
    · exact Handler.forkExecOrExit mi call proc ran
  obtain ⟨⟨_, ready, kept⟩, _⟩ := ChildCases.handlerKept inv mi pending ran
  exact ⟨rows.1, ready.actions, rows.2, kept⟩

/-- A reply: the branch split and the completion (the caller's return to user mode with its
signals, its block, exit or new image) are `InitSame.reply`; the five leaves above are the
handlers' own effects. -/
theorem step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Pid1Facts u :=
  of_init (InitSame.reply
    (fun tid task found => mi.seccomp tid task found) step
    (fun _ idle got => replyNotify inv mi idle got)
    (fun _ call _ pending ran => replyHandler inv mi call pending ran)
    (fun _ _ _ _ current found phase ran => replyExit inv mi current found phase ran)
    (fun _ _ _ current found phase ran => replyExec inv mi current found phase ran)
    (fun _ _ _ _ _ current found phase ran => replyStart inv mi current found phase ran))

theorem step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Pid1Facts u := by
  obtain ⟨result, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, procs⟩ := mi.procs
  exact of_init (ResumeFacts.run ⟨⟨init mi.pid1, procs.leaders⟩, mi.defaultActions, mi.sockets⟩ procs.waits
    (fun _ _ _ found blocked => mi.pid1Ctx.blocked_number found blocked) ran)

/-- Every scheduling decision, including the signals it delivers and a group exit it queues:
`InitSame.schedule` (`Machine/Pid1Init.lean`). -/
theorem step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Pid1Facts u := by
  obtain ⟨child, facts⟩ := mi.procs
  exact of_init (pid1Facts_schedule (init mi.pid1) mi.defaultActions facts.leaders step)

theorem step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Pid1Facts u := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

theorem step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Pid1Facts u := by
  have view := LinuxUserProofs.EngineProjection.network_view step
  refine ⟨network_pid1Quiet mi.pid1.pid1Quiet view, network_pid1Process mi.pid1.pid1Process view,
    network_noKvm mi.pid1.noKvm view, ?_⟩
  intro t found
  refine mi.pid1.settled t ?_
  rw [← found]
  simp only [KernelData.task?, (Pid1View.network step).tasks]

theorem step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Pid1Facts u := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
  contradiction

end Pid1
end Fields

end ProvableZdr.Gate.Proof
