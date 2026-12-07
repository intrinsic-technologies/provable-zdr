import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.Machine.BlockedReply
import ProvableZdr.Gate.Proof.Machine.ProcessExitStages
import ProvableZdr.Gate.Proof.Machine.ProcessArch
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl
import ProvableZdr.Gate.Proof.Files.DupDispatch
import ProvableZdr.Gate.Contracts.Coverage.ScheduleWalk
import ProvableZdr.Gate.Proof.ReplyResult
import ProvableZdr.Gate.Proof.Pid1Prov.SyscallRegisters
import ProvableZdr.Gate.Contracts.Coverage.Preservation

/-! # How each decision kind changes PID 1's phase and user context

One statement per decision kind, from the source's `Invariant` and `MachineInv`. They are the
kernel-side input of the `pid1Ctx` field (`Fields/Pid1Ctx.lean`) and of the non-instruction cases
of `GateTransferCoverage` (`TransferCoverage.lean`).

* A decision that is not an instruction of PID 1 (`schedule`, `reply`, `resume`, and a `run` of
  another task) satisfies `Coverage.CtxFrame`: PID 1's saved context is kept, a switch may park its
  live context, and a context it resumes with was parked or is a pending or blocked call completed.
* An instruction of PID 1 (`run_pid1`) leaves its task in user mode, pending at a measured `SYSCALL`
  with the entry that instruction saves (`Issued`, the converse of `Syscall.engineStep_syscall`),
  or with no saved user context after a fatal trap.

The statements marked open are the remaining leaves. `handler_kept`, `exit_kept`, `exec_kept`,
`start_kept` and `resume_kept` are handler walks: `Coverage.Kept` across `Syscalls.execute` and its
siblings, for which `Coverage/KernelWalk.lean` has the closure lemmas. `run_census` is the shared
forward instruction census; `run_pid1` and `run_df` follow from it. `syscall_registers` is the
program-position fact at the measured `SYSCALL` sites. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Census.Prov

namespace Pid1Phase

/-- Every accepted scheduling decision: a switch parks PID 1's live registers or installs its
parked context, and the signals it delivers and a group exit it queues keep the rest. -/
theorem schedule {h s w u es tid} (_inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) : Coverage.CtxFrame s u :=
  Coverage.ctxFrame_schedule (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
    mi.pid1.pid1Quiet mi.pid1.pid1Process
    (fun _ _ _ found phase => mi.pid1Ctx.not_interrupted found phase) step

/-- Open (handler walk). The handler of a pending call keeps PID 1's saved context on the kernel
it returns, leaves default dispositions and a live init, never restores a signal frame, and for
PID 1's own call does not end in `execve`'s outcome. The `Handled` walks cover the same
handlers; they need `Coverage.Kept` as one more field. -/
theorem handler_kept {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    {call : KernelData.PendingSyscall s.external t}
    (pending : s.external.pendingSyscall? t = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Coverage.Handled s r ∧ (t = pid1 → ∀ entry stack, r.outcome ≠ .executes entry stack) :=
  ChildCases.handlerKept inv mi pending ran

/-- A staged exit preserves the parent frame and the delivery preconditions. -/
theorem exit_kept {h s w answers t task work r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (current : s.external.current = some t)
    (found : s.external.task? t = some task) (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) =
      .ok r) :
    Coverage.Handled s r ∧ (t = pid1 → ∀ entry stack, r.outcome ≠ .executes entry stack) :=
  ChildCases.exitKept inv mi current found phase ran

/-- The process and pending-exec fields exclude a staged exec. -/
theorem exec_kept {h s w answers t task r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (phase : task.phase = .exec)
    (ran : Syscalls.runOutcome s.external answers Syscalls.finishExec (Engine.cpuInfo P) = .ok r) :
    Coverage.Handled s r :=
  (ChildCases.noExecPhase mi found phase).elim

/-- Starting a cloned thread preserves the parent frame. -/
theorem start_kept {h s w answers t task context address result}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (phase : task.phase = .starting context address)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start address) (Engine.cpuInfo P) =
      .ok result) :
    Coverage.Kept s.external result.kernel ∧ Files.DeliveryReady result.kernel :=
  ChildCases.startKept inv mi current found phase ran

/-- Every accepted reply: the parent notification and the completion of a call are walked in
`Coverage/ReplyWalk.lean`; the handlers are the four statements above. -/
theorem reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) : Coverage.CtxFrame s u :=
  Coverage.ctxFrame_reply mi.pid1Ctx mi.seccomp step
    (fun _ _ _ pending ran => handler_kept inv mi pending ran)
    (fun _ _ _ _ current found phase ran => exit_kept inv mi current found phase ran)
    (fun _ _ _ current found phase ran => exec_kept inv mi current found phase ran)
    (fun _ _ _ _ _ current found phase ran => start_kept inv mi current found phase ran)

open LinuxUser.Syscalls in
private theorem mappingTasksKept {k : KernelData} {nr : BitVec 64} {raw answers cpu r}
    (member : nr.toNat ∈ [10,11,12]) (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    r.kernel.tasks = k.tasks := by
  have returning (op : RawArguments → SysM (BitVec 64))
      (which : catalog.lookup nr = some (Handler.returning op))
      (body : ∀ {c last : Context} {v}, (op raw).run c = .ok (v,last) → last.kernel.tasks = c.kernel.tasks) :
      r.kernel.tasks = k.tasks := by
    obtain ⟨_, _, _, _, run, _, sweep, eq⟩ := Files.dispatch_return which ran
    exact eq ▸ (Files.driver_tasks sweep).trans (body run)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with n | n | n
  · apply returning (fun a => Syscalls.Memory.Mprotect.execute (.decode a))
      (by rw [show nr = 10 from BitVec.eq_of_toNat_eq n]; rfl)
    intro c last v run
    apply (privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.mprotectResultWith)
      (P := fun u => u.tasks = c.kernel.tasks) _ run
    intro slot sp choice
    unfold Syscalls.Memory.Mprotect.effect
    repeat' first | rfl | split | cases choice
  · apply returning (fun a => Syscalls.Memory.Munmap.execute (.decode a))
      (by rw [show nr = 11 from BitVec.eq_of_toNat_eq n]; rfl)
    intro c last v run
    apply (privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.munmapResultWith)
      (P := fun u => u.tasks = c.kernel.tasks) _ run
    intro slot sp choice
    cases choice <;> simp only [Syscalls.Memory.Munmap.effect] <;> split <;> rfl
  · apply returning (fun a => Syscalls.Memory.Brk.execute (.decode a))
      (by rw [show nr = 12 from BitVec.eq_of_toNat_eq n]; rfl)
    intro c last v run
    exact ((privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.brkTables) run).1

/-- The descriptor, pause, credential, and thread-local setters cannot install
a send wait on another task. -/
private theorem simpleChildSend {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (other : tid ≠ pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2,3,16,33,34,117,119,158,218])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (old : Coverage.SendWaitNumber s.external) : Coverage.SendWaitNumber r.kernel := by
  let nr := Engine.syscallNumber call.entry.context
  change nr.toNat ∈ _ at member
  change Syscalls.execute _ nr _ _ _ = _ at ran
  have tables (same : r.kernel.tasks = s.external.tasks) :=
    old.of_kept (Coverage.WaitsKept.same same)
  have callerOnly (t : Task) (eq : r.kernel = s.external.setTask tid t) :
      Coverage.SendWaitNumber r.kernel := by
    intro e it held
    apply old e it
    simpa only [Coverage.WaitingAt, eq, task?_setTask, ite_eq_right other] using held
  have setters (kind : Syscalls.Setresid.Kind)
      (which : Syscalls.catalog.lookup nr = some (Syscalls.Handler.returning (Syscalls.Setresid.execute kind))) :
      Coverage.SendWaitNumber r.kernel := by
    obtain ⟨_, _, _, _, body, _, sweep, final⟩ := Files.dispatch_return which ran
    rw [final]
    apply Coverage.SendWaitNumber.of_kept _ (.same (Files.driver_tasks sweep))
    apply old.of_kept
    let keep := Coverage.WaitsKept s.external
    have edit (f : Task → Credentials) : Files.WriteActions.KernelKeeps keep
        (Syscalls.modifyCurrentTask fun t => {t with credentials := f t}) := by
      intro c last v prior step
      obtain ⟨_, _, _, found, eq⟩ := Contracts.Attempt.modifyCurrentTask_run step
      rw [eq]
      exact prior.trans (.setTask found (fun _ _ h => h))
    have errors (es : List Syscalls.Errno) : Files.WriteActions.KernelKeeps keep (Syscalls.readErrorAnswer? es) := by
      intro c last v h run
      rw [Walk.Reads.errors es run]
      exact h
    have bodyKeeps (raw : Syscalls.RawArguments) :
        Files.WriteActions.KernelKeeps keep (Syscalls.Setresid.execute kind raw) := by
      unfold Syscalls.Setresid.execute
      cases kind <;> dsimp only <;> repeat' first
        | with_reducible apply edit
        | with_reducible exact Files.WriteActions.KernelKeeps.getState
        | with_reducible exact Files.WriteActions.KernelKeeps.task
        | with_reducible apply errors
        | with_reducible apply Files.WriteActions.KernelKeeps.required
        | with_reducible exact Files.WriteActions.KernelKeeps.process
        | with_reducible exact Files.WriteActions.KernelKeeps.current
        | with_reducible exact Files.WriteActions.KernelKeeps.peekError
        | with_reducible apply Files.WriteActions.KernelKeeps.ret
        | with_reducible apply Files.WriteActions.KernelKeeps.stop
        | with_reducible apply Files.WriteActions.KernelKeeps.branch
        | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
        | split
    exact bodyKeeps _ (.refl _) body
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with n | n | n | n | n | n | n | n | n
  · rw [show nr = 2 from BitVec.eq_of_toNat_eq n] at ran
    exact tables (Files.open_dispatch_process_tables ran).1
  · rw [show nr = 3 from BitVec.eq_of_toNat_eq n] at ran
    exact tables (congrArg Prod.snd (ProcOpen.close_dispatch_frames mi.sockets ran).1)
  · have eq : nr = 16 := BitVec.eq_of_toNat_eq n
    have site := ChildCases.ioctlSite mi call eq
    rw [eq] at ran
    apply old.of_kept
    refine (Walk.dispatch_rel (R := Coverage.WaitsKept s.external) (post := fun out => ∃ v, out = .returns v)
      (handler := fun raw => Syscalls.growingStacks (Syscalls.Ioctl.execute (.decode raw))) rfl ?_
      (fun held q => held.trans (.same q.tasks)) ran).1
    exact Procs.ioctl_body_preserves _ (fun g a b c d e h => h.trans (.same (Quiet.grow g a b c d e).tasks))
      (fun h frame => by cases frame; exact h.trans (.same rfl)) (fun _ h => h.trans (.same rfl))
      (.refl _) site
  · rw [show nr = 33 from BitVec.eq_of_toNat_eq n] at ran
    exact tables (Files.dup2_dispatch mi.sockets ran).1.tasks
  · rw [show nr = 34 from BitVec.eq_of_toNat_eq n] at ran
    refine (Walk.dispatch_rel (R := Coverage.SendWaitNumber) (post := fun _ => True)
      (handler := fun _ => Syscalls.Pause.execute) rfl ?_ (fun h q => h.of_kept (.same q.tasks)) ran).1
    intro last out body
    obtain ⟨_, who, t, en, cur, _, _, eq⟩ := Contracts.Attempt.block_run_frame (w := .pause) body
    obtain rfl : who = tid := Option.some.inj (cur.symm.trans call.selected)
    refine ⟨?_, trivial⟩
    intro e it held
    apply old e it
    simpa only [Coverage.WaitingAt, eq, task?_setTask, ite_eq_right other] using held
  · apply setters .user
    rw [show nr = 117 from BitVec.eq_of_toNat_eq n]; rfl
  · apply setters .group
    rw [show nr = 119 from BitVec.eq_of_toNat_eq n]; rfl
  · rcases (Procs.arch_result mi call (BitVec.eq_of_toNat_eq n) ran).2 with eq | eq
    · rw [eq]; exact old
    · exact callerOnly _ (congrArg Syscalls.Result.kernel eq)
  · rw [show nr = 218 from BitVec.eq_of_toNat_eq n] at ran
    rcases VM.setTidAddress_every (cpu := Engine.cpuInfo P) s.external tid call.task
      (Engine.syscallArguments call.entry.context) answers
      call.selected (Option.get_mem call.present) mi.pid1.noKvm with ⟨_, refused⟩ | eq
    · cases ran.symm.trans refused
    · exact callerOnly _ (congrArg Syscalls.Result.kernel (Except.ok.inj (ran.symm.trans eq)))

/-- For an already blocked PID 1, an ordinary child call cannot change a
different wait into a vsock send. The handler walk must retain the wait kind. -/
theorem reply_send.blockedPeerSend {s : KernelState} {tid answers r e wait it}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid) (other : tid ≠ pid1)
    (number : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,8,9,19,20,302])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (before : Coverage.WaitingAt s.external pid1 e wait)
    (after : Coverage.WaitingAt r.kernel pid1 e (.socket (.vsock (.send it)))) :
    ∃ prev, wait = .socket (.vsock (.send prev)) := by
  obtain ⟨was, lookup, phase⟩ := Receive.childReply_send_origin mi call other ran after
  obtain ⟨prior, found, blocked⟩ := before
  cases Option.some.inj (lookup.symm.trans found)
  exact ⟨it, (Task.Phase.blocked.inj (blocked.symm.trans phase)).2⟩

/-- The child exec and exit paths can retire tasks. A surviving parent send
wait on these paths already existed at the same saved entry. -/
theorem reply_send.lifecyclePeerSend {s : KernelState} {tid answers r e it}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid) (other : tid ≠ pid1)
    (number : (Engine.syscallNumber call.entry.context).toNat ∈ [59,231])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (after : Coverage.WaitingAt r.kernel pid1 e (.socket (.vsock (.send it)))) :
    ∃ prev, Coverage.WaitingAt s.external pid1 e (.socket (.vsock (.send prev))) := by
  exact ⟨it, Receive.childReply_send_origin mi call other ran after⟩

/-- Case of `reply_send`: the completed handler of a task other than PID 1 leaves PID 1, which was
pending at `e` or blocked there on a wait other than a vsock send, waiting on a vsock send. -/
theorem reply_send.otherHandlerInstall {h s w u es answers} {tid : Tid} {r : Syscalls.Result}
    {prior : LinuxUser.Task} {e : SyscallEntry} {it : SocketTransfer}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (old : Coverage.SendWaitNumber s.external)
    (current : s.external.current = some tid)
    (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es)
    (handled : Coverage.Handled s r)
    (noExec : tid = pid1 → ∀ entry stack : Nat, r.outcome ≠ .executes entry stack)
    (fork : ¬Engine.syscallNumber call.entry.context = 57)
    (complete : Coverage.WaitsKept r.kernel u.external)
    (parent : ¬tid = pid1)
    (was : s.external.task? pid1 = some prior)
    (changed : prior.phase = .syscall e ∨
      ∃ w, prior.phase = .blocked e w ∧
        ∀ prev : SocketTransfer, w ≠ .socket (.vsock (.send prev)))
    (installedWait : Coverage.WaitingAt r.kernel pid1 e (.socket (.vsock (.send it)))) :
    (Engine.syscallNumber e.context).toNat = 1 := by
  have census : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers,
      n ∈ [2,3,16,33,34,117,119,158,218] ∨ n ∈ [59,231] ∨ n ∈ [10,11,12] ∨
      n ∈ [0,1,8,9,19,20,302] := by decide
  rcases census _ (mi.childCalls.pending_number parent call) with simple | lifecycle | mapping | ordinary
  · exact simpleChildSend mi call parent simple ran old e it installedWait
  · obtain ⟨prev, before⟩ := reply_send.lifecyclePeerSend mi call parent lifecycle ran installedWait
    exact old e prev before
  · exact (old.of_kept (.same (mappingTasksKept mapping ran))) e it installedWait
  · rcases changed with pendingParent | ⟨w, blocked, different⟩
    · have subset : [0,1,8,9,19,20,302] ⊆ closedReplyNumbers := by decide
      obtain ⟨frame, _⟩ := Handlers.closed (Files.DeliveryReady.of_process mi.pid1.pid1Process
        mi.defaultActions) mi.sockets (ChildCases.callerTargets mi call) (ChildCases.ioctlSite mi call)
        (subset ordinary) ran
      obtain ⟨new, found, send⟩ := installedWait
      obtain ⟨before, lookup, _, _, _, waits, _⟩ := frame.replied.tasks pid1 new found
      cases Option.some.inj (was.symm.trans lookup)
      rcases waits e (.inl ⟨_, send⟩) with (⟨_, ph⟩ | ⟨_, ph⟩) | ⟨_, sel⟩
      · rw [pendingParent] at ph; contradiction
      · rw [pendingParent] at ph; contradiction
      · exact (parent (Option.some.inj (current.symm.trans sel))).elim
    · obtain ⟨prev, eq⟩ := reply_send.blockedPeerSend mi call parent ordinary ran
        ⟨prior, was, blocked⟩ installedWait
      exact (different prev eq).elim

private theorem sendNumber_reap {k : KernelData} (old : Coverage.SendWaitNumber k)
    (pid : ProcessId) : Coverage.SendWaitNumber (k.reapProcess pid) := by
  rintro e it ⟨task, found, blocked⟩
  simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_map] at found
  obtain ⟨prior, was, rfl⟩ := Option.map_eq_some_iff.mp found
  apply old e it
  refine ⟨prior, was, ?_⟩
  split at blocked
  · split at blocked
    · cases blocked
    · exact blocked
  · exact blocked

private theorem sendNumber_prepared {k u : KernelData} {pid queue}
    (old : Coverage.SendWaitNumber k)
    (ran : k.prepareParentNotification pid = .ok (u, queue)) : Coverage.SendWaitNumber u := by
  unfold KernelData.prepareParentNotification at ran
  dsimp only [pure, bind, Except.bind] at ran
  repeat' first
    | contradiction
    | (cases ran; first | exact old | split <;> first | exact old | exact sendNumber_reap old _)
    | split at ran

private theorem sendNumber_finished {k u : KernelData} {pid status reported events}
    (old : Coverage.SendWaitNumber k)
    (ran : k.finishProcess pid status reported = .ok (u, events)) : Coverage.SendWaitNumber u := by
  unfold KernelData.finishProcess at ran
  dsimp only [pure, bind, Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair prepared
  obtain ⟨v, queue⟩ := pair
  have kept := sendNumber_prepared (k := k.modifyProcess pid _) old prepared
  cases queue <;> cases ran <;> exact kept

/-- Case of `reply_send`: an exit stage of the current task leaves PID 1, which was pending at `e`
or blocked there on a wait other than a vsock send, waiting on a vsock send. -/
theorem reply_send.exitStageInstall {h s w u es answers} {tid : Tid} {task : LinuxUser.Task}
    {work : Task.ExitWork} {r : Syscalls.Result}
    {prior : LinuxUser.Task} {e : SyscallEntry} {it : SocketTransfer}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (old : Coverage.SendWaitNumber s.external)
    (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) =
      .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es)
    (handled : Coverage.Handled s r)
    (noExec : tid = pid1 → ∀ entry stack : Nat, r.outcome ≠ .executes entry stack)
    (was : s.external.task? pid1 = some prior)
    (changed : prior.phase = .syscall e ∨
      ∃ w, prior.phase = .blocked e w ∧
        ∀ prev : SocketTransfer, w ≠ .socket (.vsock (.send prev)))
    (installedWait : Coverage.WaitingAt r.kernel pid1 e (.socket (.vsock (.send it)))) :
    (Engine.syscallNumber e.context).toNat = 1 := by
  obtain ⟨child, facts⟩ := mi.procs
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨init, atInit, _, alive, _⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (atInit.symm.trans found)
    simp [Task.exitWork, phase] at alive
  let A (k : KernelData) := Procs.ExitGroupCall.Active child k ∧ k.current = some tid ∧
    k.task? tid = some task ∧ Coverage.SendWaitNumber k
  obtain ⟨last, body, kernel⟩ := Walk.runOutcome_ok ran
  have kept : Coverage.SendWaitNumber last.kernel := by
    apply Walk.retry_exit (P := A) (Q := fun _ k => Coverage.SendWaitNumber k) _ _
      (show A s.external from ⟨.of_machine mi facts, current, found, old⟩) body
    · rintro k id base n perm kind ⟨active, sel, row, send⟩
      refine ⟨active.grow _ _ _ _ _, ?_⟩
      unfold StackGrowth.grow
      split <;> exact ⟨sel, row, send⟩
    · rintro ctx post out ⟨active, selected, owner, send⟩ raw
      have same {k : KernelData} (eq : k.task? pid1 = ctx.kernel.task? pid1) :
          Coverage.SendWaitNumber k := by
        intro e it wait
        exact send e it (by simpa only [Coverage.WaitingAt, eq] using wait)
      cases stage : work.stage with
      | cleanup =>
        obtain ⟨_, mid, next, frame, eq⟩ :=
          Procs.exit_cleanup_body active.handler.facts selected owner stage raw
        apply same
        rw [eq]
        change (mid.modifyTask tid _).task? pid1 = _
        rw [task?_modifyTask, ite_eq_right off]
        cases frame
        rfl
      | release =>
        obtain ⟨_, _, _, tasks, _⟩ :=
          Procs.exit_release_body active.handler active.sockets selected owner phase stage raw
        apply same
        have lookup := VM.finishExitStage_task ctx.kernel tid work .notify pid1
        rw [ite_eq_right off] at lookup
        simpa only [KernelData.task?, tasks] using lookup
      | notify =>
        obtain ⟨_, retired, _, _, _, frame, finished⟩ :=
          Procs.exit_notify_finish active.handler.facts off selected owner stage raw
        exact sendNumber_finished (same ((frame.task pid1).trans (ite_eq_right off))) finished
  exact kept e it (kernel ▸ installedWait)

/-- Preserve the saved call number through the actual reply branch. A returning
or exiting PID 1 has no send wait. Its writes, pauses and forks have known
outcomes; the remaining pending cases distinguish newly installed waits. -/
theorem reply_send {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) : Coverage.SendWaitNumber u.external := by
  have old := mi.pid1Ctx.sendWaitNumber
  rcases reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨tid, current, branches⟩
  · obtain ⟨_, facts⟩ := mi.procs
    simp [KernelData.notifyParent, facts.noNotification] at notify
  · rcases branches with ⟨call, r, pending, ran, done_⟩ | exitStage | execStage | start
    · obtain ⟨handled, noExec⟩ := handler_kept inv mi pending ran
      by_cases fork : Engine.syscallNumber call.entry.context = 57
      · exact old.fork mi call fork ran done_
      have complete := (ScheduleRows.complete handled.2.1 handled.2.2 done_).waits
      by_cases parent : tid = pid1
      · subst tid
        by_cases write : (Engine.syscallNumber call.entry.context).toNat = 1
        · exact Coverage.SendWaitNumber.write call write handled done_
        by_cases pause : Engine.syscallNumber call.entry.context = 34
        · exact Coverage.SendWaitNumber.pause mi call pending pause step
        cases outcome : r.outcome with
        | returns value => exact Coverage.SendWaitNumber.returns handled.2.1 outcome done_
        | exits => exact Coverage.SendWaitNumber.exits outcome done_
        | restores ctx fp => exact (handled.2.2 ctx fp outcome).elim
        | executes entry sp => exact (noExec rfl entry sp outcome).elim
        | blocked =>
          obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
          obtain ⟨_, _, registers⟩ := mi.pid1Ctx.pending found phase
          exact Coverage.SendWaitNumber.of_kept (BlockEntry.pid1 call registers.1.allowed
            (ChildCases.callerTargets mi call) mi.sockets (ChildCases.ioctlSite mi call)
            old write pause ran outcome) complete
      · apply Coverage.SendWaitNumber.of_kept _ complete
        apply old.of_phase_frame handled.1.saved
        intro prior e it was changed installedWait
        exact Pid1Phase.reply_send.otherHandlerInstall inv mi step old current call pending ran
          done_ handled noExec fork complete parent was changed installedWait
    · obtain ⟨task, work, r, found, phase, ran, done_⟩ := exitStage
      obtain ⟨handled, noExec⟩ := exit_kept inv mi current found phase ran
      apply Coverage.SendWaitNumber.of_kept _ (ScheduleRows.complete handled.2.1 handled.2.2 done_).waits
      apply old.of_phase_frame handled.1.saved
      intro prior e it was changed installedWait
      exact Pid1Phase.reply_send.exitStageInstall inv mi step old current found phase ran done_
        handled noExec was changed installedWait
    · obtain ⟨task, r, found, phase, ran, done_⟩ := execStage
      exact (ChildCases.noExecPhase mi found phase).elim
    · obtain ⟨task, ctx, addr, r, found, phase, ran, done_⟩ := start
      exact old.of_kept (StartFields.completed mi found phase ran done_).waits

/-- A retry keeps PID 1's saved context and can only retain the old selection. The return
path rejects a restart code for PID 1 because PID 1 has no pending signal. -/
theorem resume_saved {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .ok r) :
    Coverage.Kept s.external r.kernel := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_, _, _, found, phase, _, rows⟩ :=
    Resume.resume_rows ready mi.sockets (ChildCases.reachedWaits inv mi tid) ran
  refine ⟨rows.saved phase ?_, rows.current pid1⟩
  rintro rfl
  exact ⟨mi.pid1.pid1Quiet.not_pending found, mi.pid1Ctx.blocked_number found phase⟩

/-- One step of a blocked call keeps PID 1's saved
context: a completed call parks `entry.complete value`, PID 1 has no pending signal and so is
never interrupted. Any successor selection was already selected, and no task enters user mode. -/
theorem resume_kept {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .ok r) :
    Coverage.Kept s.external r.kernel ∧
      ∀ new, r.kernel.task? pid1 = some new → new.phase = .user →
        ∃ old, s.external.task? pid1 = some old ∧ old.phase = .user := by
  refine ⟨resume_saved inv mi ran, ?_⟩
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_, _, _, _, _, _, rows⟩ :=
    Resume.resume_rows ready mi.sockets (ChildCases.reachedWaits inv mi tid) ran
  intro new found user
  obtain ⟨old, was, _, prior, _⟩ := rows.tasks pid1 new found
  exact ⟨old, was, prior user⟩

private theorem next_of_guard {guard : Bool} {result : Step.Result} {u events}
    (step : (if guard then .reject else result) = Step.Result.next u events) :
    result = .next u events := by
  cases guard <;> simp_all

def ResumeSendSource {s : KernelState} {tid : Tid} {answers : List Syscalls.Answer}
    (mi : MachineInv s) : Prop :=
  ∀ {r : Syscalls.Result} {prior : LinuxUser.Task} {e : SyscallEntry} {it : SocketTransfer}
    {es : List Event},
    Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .ok r →
    es = r.events →
    Engine.step P s (.resume tid answers) = .next {s with external := r.kernel} es →
    s.external.task? pid1 = some prior →
    (prior.phase = .syscall e ∨
      ∃ w, prior.phase = .blocked e w ∧
        ∀ prev : SocketTransfer, w ≠ .socket (.vsock (.send prev))) →
    Coverage.WaitingAt r.kernel pid1 e (.socket (.vsock (.send it))) →
    tid = pid1 → False

/-- Every accepted resume: the successor is the source with the handler's kernel, so PID 1's
live registers are the ones it had. -/
theorem resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : Coverage.CtxFrame s u := by
  cases ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) with
  | error stop =>
    have result := step
    simp only [Engine.step] at result
    have body := next_of_guard (next_of_guard (next_of_guard result))
    rw [ran] at body
    cases stop <;> contradiction
  | ok r =>
    obtain ⟨rfl, _⟩ := accepted_resume_state ran step
    obtain ⟨kept, users⟩ := resume_kept inv mi ran
    refine ⟨fun new found =>
      let ⟨old, was, phase⟩ := kept.saved new found
      ⟨old, was, .inl phase⟩, ?_⟩
    intro selected
    have current : s.external.current = some pid1 := kept.selected selected.1
    have user := selected.2
    change (r.kernel.task? pid1).any (fun t => t.phase.isUser) = true at user
    cases found : r.kernel.task? pid1 with
    | none => simp [found] at user
    | some new =>
      rw [found] at user
      have isUser : new.phase.isUser = true := by simpa using user
      have phase : new.phase = .user := by
        cases tag : new.phase <;>
          first | rfl | (rw [tag] at isUser; simp [Task.Phase.isUser] at isUser)
      obtain ⟨old, was, oldUser⟩ := users new found phase
      exact ⟨_, .inl ⟨⟨current, by rw [was]; simp [oldUser, Task.Phase.isUser]⟩, rfl⟩, rfl, rfl⟩

/-- Case of `resume_send`: an accepted resume leaves PID 1, which was pending at `e` or blocked
there on a wait other than a vsock send, waiting on a vsock send. -/
theorem resume_send.installedSend {h s w es tid answers} {r : Syscalls.Result}
    {prior : LinuxUser.Task} {e : SyscallEntry} {it : SocketTransfer}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .ok r)
    (events : es = r.events)
    (step : Engine.step P s (.resume tid answers) = .next {s with external := r.kernel} es)
    (was : s.external.task? pid1 = some prior)
    (changed : prior.phase = .syscall e ∨
      ∃ w, prior.phase = .blocked e w ∧
        ∀ prev : SocketTransfer, w ≠ .socket (.vsock (.send prev)))
    (installedWait : Coverage.WaitingAt r.kernel pid1 e (.socket (.vsock (.send it)))) :
    (source : ResumeSendSource (s := s) (tid := tid) (answers := answers) mi) →
    (Engine.syscallNumber e.context).toNat = 1 := by
  intro source
  by_cases self : tid = pid1
  · exact (source ran events step was changed installedWait self).elim
  · have frame := KernelFrame.resume mi step
    obtain ⟨new, found, blocked⟩ := installedWait
    obtain ⟨old, wasOld, changedWait⟩ :=
      frame.passive.waits pid1 e _ (Ne.symm self) ⟨new, found, blocked⟩
    cases changedWait with
    | same wait =>
      exact mi.pid1Ctx.sendWaitNumber e it wasOld

/-- Resumption can advance an existing send iterator. A transition from a
different wait kind requires the resume operation for that source wait. -/
theorem resume_send {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es)
    (source : ResumeSendSource (s := s) (tid := tid) (answers := answers) mi) :
    Coverage.SendWaitNumber u.external := by
  cases ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) with
  | error stop =>
    simp only [Engine.step] at step
    have body := next_of_guard (next_of_guard (next_of_guard step))
    rw [ran] at body
    cases stop <;> contradiction
  | ok r =>
    obtain ⟨rfl, events⟩ := accepted_resume_state ran step
    apply mi.pid1Ctx.sendWaitNumber.of_phase_frame (resume_kept inv mi ran).1.saved
    intro prior e it was changed installedWait
    exact Pid1Phase.resume_send.installedSend inv mi ran events step was changed installedWait
      (source := source)

/-- The instruction attempt of another task, including its arrival at `SYSCALL` and a
default-action trap. -/
theorem run_other {h s w u es inputs} (_inv : Invariant installed h s w) (mi : MachineInv s)
    (idle : ¬ Control.selected s)
    (step : Engine.step P s (.run inputs) = .next u es) : Coverage.CtxFrame s u := by
  have platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  have process := mi.pid1.pid1Process
  have actions := mi.defaultActions
  cases curr : s.external.current with
  | none => simp [Engine.step, curr] at step
  | some tid =>
    simp only [Engine.step, curr, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
      ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => rw [user] at step; contradiction
    | some task =>
      simp only [user] at step
      have other : tid ≠ pid1 := by
        rintro rfl
        refine idle ⟨curr, ?_⟩
        rw [TaskAt.lookup task.toTaskAt]
        simpa using task.user
      have notCurrent : s.external.current ≠ some pid1 := by
        rw [curr]
        exact fun eq => other (Option.some.inj eq)
      refine Coverage.CtxFrame.of_kept ?_ notCurrent
      cases ran : Attempt.run P s task inputs with
      | completed next =>
        rw [ran] at step; cases step
        exact Coverage.Kept.attempt platform inputs task (.inl ran)
      | syscall next =>
        simp only [ran] at step
        cases callerFound : next.external.userExecution? tid with
        | none => rw [callerFound] at step; contradiction
        | some caller =>
          rw [callerFound] at step; cases step
          exact (Coverage.Kept.attempt platform inputs task (.inr (.inl ran))).trans
            ⟨Coverage.Pid1Kept.setTask _ tid _ (fun eq => (other eq).elim), id⟩
      | trap fault next =>
        simp only [ran] at step
        cases reached : next.external.taskAt? tid with
        | none => rw [reached] at step; contradiction
        | some ref =>
          rw [reached] at step
          have prior := Coverage.Kept.attempt platform inputs task (.inr (.inr ⟨_, ran⟩))
          obtain ⟨root, groups, threads⟩ :=
            Files.attempt_processes platform inputs task (.inr (.inr ⟨fault, ran⟩))
          apply prior.trans
          apply Coverage.Kept.trapped_default ref (root.trans process.rootNamespace) _ _ step
          · obtain ⟨t, found, group, _, _⟩ := process.task
            apply Option.map_eq_some_iff.mp
            rw [threads, found, Option.map_some, group]
          · intro p present sig
            have before : s.external.process? ref.task.process = some p := by
              simpa only [KernelData.process?, groups] using present
            rcases actions _ _ before sig with default | ignored
            · simp [Engine.forcedHandler, default]
            · simp [Engine.forcedHandler, ignored]
      | reject | gap => rw [ran] at step; contradiction

/-- Open. PID 1 at a measured `SYSCALL` holds its wrapper's registers: the row's number in a
zero-extended RAX, a number PID 1 issues, and the constant arguments of `socket`, `kill`, the NSM
`ioctl`, `open` and `pipe2`. The wrapper's prelude ran before, which the backward lemmas read from
the classification of the earlier edges, `past`. -/
theorem syscall_registers {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (past : CallSetup.PriorTransfers h)
    (selected : Control.selected s) (site : s.RIP ∈ CallSetup.syscallPCs)
    (facts : HoldsAt Census.Prov.gateTable h s (Machine.ThreadContext.capture s)) :
    Coverage.Pid1CallRegisters s.RIP (((s.regValue .rax).setWidth 32).setWidth 64).toNat
        (Engine.syscallArguments (Machine.ThreadContext.capture s)) ∧
      s.regValue .rax = ((s.regValue .rax).setWidth 32).setWidth 64 := by
  exact Pid1Prov.syscall_registers_of_table facts site

/-- The entry PID 1's `SYSCALL` saves is measured. -/
theorem measured_of_issued {h s w} {entry : SyscallEntry} (inv : Invariant installed h s w)
    (mi : MachineInv s) (past : CallSetup.PriorTransfers h) (selected : Control.selected s)
    (issued : Issued s entry)
    (facts : HoldsAt Census.Prov.gateTable h s (Machine.ThreadContext.capture s)) :
    Coverage.MeasuredEntry entry := by
  obtain ⟨regs, rax⟩ := syscall_registers inv mi past selected issued.site facts
  have number : Engine.syscallNumber entry.context =
      ((s.regValue .rax).setWidth 32).setWidth 64 := by
    unfold Engine.syscallNumber
    rw [issued.rax]
  refine ⟨s.RIP, issued.ret, ?_, ?_, ?_⟩
  · rw [number, issued.arguments]
    exact regs
  · rw [number, issued.rax]
    exact rax
  · intro v
    exact (issued.df v).trans (mi.pid1Ctx.df selected)

/-- The `pid1Ctx` field across every accepted decision, given the classification of the earlier
edges. This is the field's step in the joint history induction
(`Coverage.transfers_step`, `Invariant.inductHistory`). -/
theorem ctx_step_of_run {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (runCase : ∀ {inputs u es}, Engine.step P s (.run inputs) = .next u es → Coverage.Pid1Ctx u)
    (step : Engine.step P s d = .next u es)
    (source : ∀ {tid answers}, ResumeSendSource (s := s) (tid := tid)
      (answers := answers) mi) : Coverage.Pid1Ctx u := by
  cases d with
  | run inputs => exact runCase step
  | reply answers => exact mi.pid1Ctx.of_frame inv.reached (reply inv mi step) (reply_send inv mi step)
  | resume tid answers =>
    exact mi.pid1Ctx.of_frame inv.reached (resume inv mi step)
      (resume_send inv mi step (source := source))
  | schedule tid =>
    exact mi.pid1Ctx.of_frame inv.reached (schedule inv mi step)
      (mi.pid1Ctx.sendWaitNumber.of_kept (ScheduleRows.schedule
        (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step).waits)
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | network id event => exact Coverage.pid1Ctx_network (h := h) mi.pid1Ctx step
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction

/-- No external reap is accepted. -/
theorem reapExternal {h s w u es pid} (_inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) : False := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
  contradiction

/-- No trigger is accepted. -/
theorem trigger {h s w u es id answers} (_inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) : False := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

end Pid1Phase

end ProvableZdr.Gate.Proof
