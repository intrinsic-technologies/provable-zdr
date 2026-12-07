import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillEdges
import ProvableZdr.Gate.Proof.Faithful.ResumePublication
import ProvableZdr.Gate.Proof.Machine.Fields.MasksResume
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop
import ProvableZdr.Gate.Contracts.Coverage.MachineFields

/-! # `KillStep` on resume edges

A resume edge is never PID 1's `kill` (`resume_noKillCall`: PID 1's blocked calls are not `kill`;
the parent's `killCall_resume` and `noBlockedKill_of_stop`, restated here since `ResumeKill`'s
`KillStep` cannot be imported beside `KillStep.lean`'s),
and it is a `KillKeep` step for any child `t`. The main proof's resume walk
(`Frame.Publication.resume_rows`) with `KillKeep` and `Procs.TaskLeaders` in place of `Rows`:

* the selection of the resumed task, its recorded return, the restored selection and the release
  of the wait keep every signal view;
* inside the chosen body, setter frames keep every view; a queued SIGPIPE only adds to one task's
  private queue; a fatal SIGPIPE stages its sender's group exit, which leaves `t` exiting or keeps
  `t`'s row (`staged_keep`);
* a `wait4` retry that reaps a zombie keeps every task's signal view, and keeps `t`'s group record
  up to its reaped usage: by `tasksValid`, the group of a present task is no zombie (`GroupOpen`).

No delivery runs on a resume edge, so no disposition fact is needed. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

/-! ## Frames of `t`'s row -/

/-- The fields of a task that `Marked` reads. -/
def killView (x : Task) := (x.process, x.exitWork, x.sharedSignalWake)

/-- The fields of a group that `Marked` and `groupExitOf` read. -/
def groupView (p : Process) := (p.sharedPending, p.groupExit)

theorem KillKeep.of_absent {k u : KernelData} {t : Tid} (none_ : u.task? t = none) : KillKeep k u t :=
  KillKeep.of_exiting (fun task found => by rw [none_] at found; cases found)

/-- Equal `Marked` fields for `t`'s task and its group keep the kill obligation. -/
theorem KillKeep.of_views {k u : KernelData} {t : Tid} (leaders : Procs.TaskLeaders k)
    (task : (u.task? t).map killView = (k.task? t).map killView)
    (group : (u.process? t.toProcessId).map groupView = (k.process? t.toProcessId).map groupView) :
    KillKeep k u t where
  marked old y found live := by
    cases hk : k.task? t with
    | none => rw [found, hk] at task; cases task
    | some x =>
      rw [found, hk] at task
      simp only [Option.map_some, Option.some.injEq, killView, Prod.mk.injEq] at task
      obtain ⟨proc, work, wake⟩ := task
      obtain ⟨w, p, at_, i, mem, kill⟩ := old x hk (by rw [← work]; exact live)
      rw [leaders t x hk] at at_
      rw [at_] at group
      cases hu : u.process? t.toProcessId with
      | none => rw [hu] at group; cases group
      | some q =>
        rw [hu] at group
        simp only [Option.map_some, Option.some.injEq, groupView, Prod.mk.injEq] at group
        refine ⟨by rw [wake]; exact w, q, ?_, i, by rw [group.1]; exact mem, kill⟩
        rw [proc, leaders t x hk]
        exact hu
  commit none_ some_ := by
    unfold groupExitOf at none_ some_
    cases hu : u.process? t.toProcessId with
    | none => rw [hu] at some_; cases some_
    | some q =>
      rw [hu] at group some_
      cases hk : k.process? t.toProcessId with
      | none => rw [hk] at group; cases group
      | some p =>
        rw [hk] at group none_
        simp only [Option.map_some, Option.some.injEq, groupView, Prod.mk.injEq] at group
        simp only [Option.bind_some] at none_ some_
        rw [group.2, none_] at some_
        cases some_

theorem leaders_setTask {k : KernelData} {q : Tid} {x y : Task} (old : Procs.TaskLeaders k)
    (hit : k.task? q = some x) (proc : y.process = x.process) : Procs.TaskLeaders (k.setTask q y) := by
  intro id z found
  rw [task?_setTask] at found
  split at found
  · rename_i same
    subst same
    cases found
    rw [proc]
    exact old _ x hit
  · exact old id z found

theorem leaders_modifyTask {k : KernelData} {q : Tid} (f : Task → Task) (old : Procs.TaskLeaders k)
    (proc : ∀ x, (f x).process = x.process) : Procs.TaskLeaders (k.modifyTask q f) := by
  intro id z found
  rw [task?_modifyTask] at found
  split at found
  · rename_i same
    subst same
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [proc]
    exact old _ x hx
  · exact old id z found

theorem leaders_of_kept {k u : KernelData} (kept : ScheduleRows.Kept k u) (old : Procs.TaskLeaders k) :
    Procs.TaskLeaders u := by
  intro id z found
  have v := kept.tasks id
  rw [found] at v
  cases hk : k.task? id with
  | none => rw [hk] at v; cases v
  | some x =>
    rw [hk] at v
    have same : z.process = x.process := congrArg (fun r => r.1) (Option.some.inj v)
    rw [same]
    exact old id x hk

/-- Any staged group exit is a `KillKeep` step: of `t`'s group it leaves `t` exiting (or absent),
of another group it keeps `t`'s row. -/
theorem staged_keep {k : KernelData} {pid : ProcessId} {t : Tid} (leaders : Procs.TaskLeaders k)
    (proc : Process) (status : ExitStatus) :
    KillKeep k (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)) t := by
  by_cases own : pid = t.toProcessId
  · subst own
    cases hk : k.task? t with
    | none =>
      apply KillKeep.of_absent
      have v := (ScheduleRows.group_exit k t.toProcessId proc status (k.threadsInOrder t.toProcessId)).tasks t
      rw [hk] at v
      cases hu : (VM.startGroupExitMembers k t.toProcessId proc status
          (k.threadsInOrder t.toProcessId)).task? t with
      | none => rfl
      | some _ => rw [hu] at v; cases v
    | some x =>
      have ex := staged_exiting leaders hk proc status
      rw [leaders t x hk] at ex
      exact KillKeep.of_exiting ex
  · exact KillKeep.of_row leaders (staged_row_any leaders own proc status)

/-- A fatal signal to a group stages its exit (namespace init is a gap under `DeliveryReady`). -/
theorem fatal_keep {c last : Context} {pid : ProcessId} {status : ExitStatus} {value} {t : Tid}
    (leaders : Procs.TaskLeaders c.kernel) (ready : Files.DeliveryReady c.kernel)
    (ran : (Exit.fatal pid status).run c = .ok (value, last)) :
    KillKeep c.kernel last.kernel t ∧ Procs.TaskLeaders last.kernel := by
  by_cases init : pid = .namespaceInit
  · unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, init, ready.root] at ran
    contradiction
  have ok : pid.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit, init]
  cases grp : c.kernel.process? pid with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
      StateT.run_pure, Files.commit_group_eq, grp] at ran
    contradiction
  | some p =>
    obtain ⟨x, present, identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads present (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer status grp (Nat.ne_of_lt peer) ok] at ran
    cases ran
    exact ⟨staged_keep leaders p status, leaders_of_kept (ScheduleRows.group_exit _ _ _ _ _) leaders⟩

/-! ## Reaping -/

/-- The group of `t`'s task, if present, is not reaped (main proof: `tasksValid`). -/
def GroupOpen (k : KernelData) (t : Tid) : Prop :=
  ∀ task, k.task? t = some task → (k.process? task.process).any (·.exitStatus.isNone) = true

theorem GroupOpen.of_valid {k : KernelData} {t : Tid} (valid : k.tasksValid = true) : GroupOpen k t := by
  intro x found
  unfold KernelData.tasksValid at valid
  have mem : (t, x) ∈ k.tasks.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 (t, x) mem
  simp only [Bool.and_eq_true] at row
  exact row.1.1.1.1.1.2

theorem GroupOpen.of_tables {k u : KernelData} {t : Tid} (tasks : u.tasks = k.tasks)
    (procs : u.processes = k.processes) (old : GroupOpen k t) : GroupOpen u t := by
  intro x found
  have f : k.task? t = some x := by simpa only [KernelData.task?, tasks] using found
  have o := old x f
  simpa only [KernelData.process?, procs] using o

theorem GroupOpen.setTask {k : KernelData} {q t : Tid} {x y : Task} (old : GroupOpen k t)
    (hit : k.task? q = some x) (proc : y.process = x.process) : GroupOpen (k.setTask q y) t := by
  intro z found
  rw [task?_setTask] at found
  split at found
  · rename_i same
    subst same
    cases found
    show (k.process? y.process).any _ = true
    rw [proc]
    exact old x hit
  · exact old z found

theorem reap_process {k : KernelData} {id q : ProcessId} (ne : q ≠ id) :
    (k.reapProcess id).process? q = k.process? q := by
  simp only [KernelData.reapProcess, KernelData.process?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_erase]
  split
  · exact (ne (Std.LawfulEqCmp.eq_of_compare (by assumption)).symm).elim
  · rfl

/-- Reaping a zombie and accounting its usage to the caller's group keeps every task's group and
`t`'s `Marked` fields. -/
theorem reap_keep {k : KernelData} {id caller : ProcessId} {g : Process} {usage : ResourceUsage} {t : Tid}
    (leaders : Procs.TaskLeaders k) (open_ : GroupOpen k t)
    (found : k.process? id = some g) (zombie : g.exitStatus.isSome = true) :
    KillKeep k ((k.reapProcess id).modifyProcess caller
      (fun p => {p with reapedUsage := p.reapedUsage.add usage})) t ∧
    Procs.TaskLeaders ((k.reapProcess id).modifyProcess caller
      (fun p => {p with reapedUsage := p.reapedUsage.add usage})) := by
  have view (q : Tid) := reap_task_signalView k id q
  have leadersU : Procs.TaskLeaders ((k.reapProcess id).modifyProcess caller
      (fun p => {p with reapedUsage := p.reapedUsage.add usage})) := by
    intro q z hz
    have v := view q
    change (k.reapProcess id).task? q = some z at hz
    rw [hz] at v
    cases hk : k.task? q with
    | none => rw [hk] at v; cases v
    | some x =>
      rw [hk] at v
      have same : z.process = x.process := congrArg (fun r => r.1) (Option.some.inj v)
      rw [same]
      exact leaders q x hk
  refine ⟨?_, leadersU⟩
  cases hk : k.task? t with
  | none =>
    apply KillKeep.of_absent
    have v := view t
    rw [hk] at v
    change (k.reapProcess id).task? t = none
    cases hu : (k.reapProcess id).task? t with
    | none => rfl
    | some _ => rw [hu] at v; cases v
  | some x =>
    have lead := leaders t x hk
    have ne : t.toProcessId ≠ id := by
      intro eq
      have o := open_ x hk
      rw [lead, eq, found] at o
      simp only [Option.any_some] at o
      cases e : g.exitStatus <;> simp [e] at o zombie
    apply KillKeep.of_views leaders
    · have v := congrArg (Option.map (fun r => (r.1, r.2.1, r.2.2.2.1))) (view t)
      show Option.map (fun x : Task => (x.process, x.exitWork, x.sharedSignalWake)) ((k.reapProcess id).task? t) =
        Option.map (fun x : Task => (x.process, x.exitWork, x.sharedSignalWake)) (k.task? t)
      simpa only [Option.map_map, Function.comp_def, taskSignalView, killView] using v
    · rw [SigStep.process?_modifyProcess']
      split
      · rename_i same
        subst same
        rw [reap_process ne, Option.map_map]
        cases k.process? t.toProcessId <;> rfl
      · rw [reap_process ne]

/-! ## The walk inside a resumed body -/

namespace KillResume
open Files.WriteActions LinuxUser.Syscalls.Socket

/-- The facts carried along the walk: the kill obligation since `base`, Walk.task leaders, and the
mask rows with delivery readiness. -/
abbrev Hold (t : Tid) (base k : KernelData) : Prop :=
  (KillKeep base k t ∧ Procs.TaskLeaders k) ∧ MaskSteps.ReadyRows k

abbrev Safe (t : Tid) (base : KernelData) {α : Type} (op : SysM α) := KernelKeeps (Hold t base) op

theorem kept_setter {t : Tid} {base k u : KernelData} (h : KillKeep base k t ∧ Procs.TaskLeaders k)
    (fr : SetterFrame k u) : KillKeep base u t ∧ Procs.TaskLeaders u :=
  ⟨h.1.trans (KillKeep.of_setter fr), leaders_of_setter fr h.2⟩

theorem kept_tables {t : Tid} {base k u : KernelData} (h : KillKeep base k t ∧ Procs.TaskLeaders k)
    (tasks : u.tasks = k.tasks) (procs : u.processes = k.processes) :
    KillKeep base u t ∧ Procs.TaskLeaders u :=
  kept_setter h (.of_tables tasks procs)

theorem kWithSetter {t : Tid} {base : KernelData} {α} {op : SysM α}
    (mask : MaskSteps.Safe op) (frame : SetterFrame.Action op) : Safe t base op :=
  fun h ran => ⟨kept_setter h.1 (frame ran), mask h.2 ran⟩

theorem kReadOnly {t : Tid} {base : KernelData} {α} {op : SysM α} (read : Reads op) : Safe t base op :=
  fun h ran => read ran ▸ h

theorem kListLoop {t : Tid} {base : KernelData} {α β : Type} (xs : List α) (z : β)
    (f : α → β → SysM (ForInStep β)) (each : ∀ x a, Safe t base (f x a)) : Safe t base (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact KernelKeeps.ret (base := Hold t base) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply KernelKeeps.seq (base := Hold t base) (each x z)
    rintro (_ | _) <;> first | exact KernelKeeps.ret (base := Hold t base) _ | exact ih _

theorem kRangeLoop {t : Tid} {base : KernelData} {β : Type} (r : Std.Legacy.Range) (z : β)
    (f : Nat → β → SysM (ForInStep β)) (each : ∀ i a, Safe t base (f i a)) : Safe t base (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact kListLoop _ z f each

theorem kSignal {t : Tid} {base : KernelData} (target : Tid) (receiver : Task) :
    Safe t base (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out h ran
  refine ⟨?_, MaskSteps.Safe.signal target receiver h.2 ran⟩
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  have prior : KillKeep base mid.kernel t ∧ Procs.TaskLeaders mid.kernel := eq.symm ▸ h.1
  have ready : Files.DeliveryReady mid.kernel := eq.symm ▸ h.2.2
  cases delivery with
  | dropped result => cases tail; exact prior
  | queued info =>
    obtain ⟨_, next, queued, done_⟩ := run_bind_ok tail
    cases done_; cases queued
    refine ⟨prior.1.trans (KillKeep.of_views prior.2 ?_ rfl), leaders_modifyTask _ prior.2 (fun _ => rfl)⟩
    rw [task?_modifyTask]
    split
    · rename_i same; subst same; simp only [Option.map_map, Function.comp_def]; rfl
    · rfl
  | fatal =>
    obtain ⟨caller, next, read, body⟩ := run_bind_ok tail
    obtain ⟨rfl, hit⟩ := run_getCurrentTask read
    unfold SendSignal.killCaller at body
    obtain ⟨kk, ld⟩ := fatal_keep prior.2 ready body
    exact ⟨prior.1.trans kk, ld⟩

theorem kSameTables {t : Tid} {base : KernelData} {α} {op : SysM α} (mask : MaskSteps.Safe op)
    (frame : ∀ {c l value}, op.run c = .ok (value, l) →
      l.kernel.tasks = c.kernel.tasks ∧ l.kernel.processes = c.kernel.processes) : Safe t base op := by
  intro c l v h ran
  obtain ⟨tasks, groups⟩ := frame ran
  exact ⟨kept_tables h.1 tasks groups, mask h.2 ran⟩

theorem kSetVsock {t : Tid} {base : KernelData} (id : SocketId) (st : LinuxUser.Socket.VsockState) :
    Safe t base ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  apply kSameTables (MaskSteps.Safe.setVsock id st)
  rintro _ _ _ ⟨⟩
  exact ⟨rfl, rfl⟩

theorem kSetPipe {t : Tid} {base : KernelData} (id : PipeId) (p : LinuxUser.Pipe) :
    Safe t base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  apply kSameTables (MaskSteps.Safe.setPipe id p)
  rintro _ _ _ ⟨⟩
  exact ⟨rfl, rfl⟩

theorem kNotifyReaders {t : Tid} {base : KernelData} (id : PipeId) :
    Safe t base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  apply kSameTables (MaskSteps.Safe.notifyReaders id)
  rintro _ _ _ ⟨⟩
  exact ⟨rfl, rfl⟩

local macro "kk_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.current
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.succeeds
  | with_reducible exact kReadOnly (Reads.errors _)
  | with_reducible exact kWithSetter (MaskSteps.Safe.readBuffers _ _ _) (SetterFrame.PipeIO.gather _ _ _)
  | with_reducible exact kWithSetter (MaskSteps.Safe.scatterCount _ _ _) (SetterFrame.PipeIO.scatter _ _ _)
  | with_reducible exact kWithSetter (MaskSteps.Safe.socketHeld _) (ProvableZdr.Gate.Proof.SetterFrame.VsockCall.held _)
  | with_reducible exact kWithSetter (MaskSteps.Safe.getPipe _) ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.PipeIO.held) _)
  | with_reducible exact kWithSetter (MaskSteps.Safe.pipeOf _) ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.PipeIO.lookup) _)
  | with_reducible exact kWithSetter (MaskSteps.Safe.block _) (SetterFrame.blocking _)
  | with_reducible exact kWithSetter (MaskSteps.Safe.notifyAfterWrite _ _) ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.PipeIO.notify_after_write) _ _)
  | with_reducible apply kSignal
  | with_reducible apply kSetVsock
  | with_reducible apply kSetPipe
  | with_reducible apply kNotifyReaders
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine kListLoop _ _ _ (fun _ _ => ?_)
  | with_reducible refine kRangeLoop _ _ _ (fun _ _ => ?_)
  | split)

theorem kSocketWait {t : Tid} {base : KernelData} (it : SocketTransfer) (wait : VsockWait) :
    Safe t base ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' kk_walk

theorem kResumeReceive {t : Tid} {base : KernelData} (it : SocketTransfer) (intr : Bool) :
    Safe t base (Vsock.resumeTransfer it false intr) := by
  have count : Safe t base readCount := by unfold readCount; repeat' kk_walk
  have receive : Safe t base (Vsock.receive it true) := by
    unfold Vsock.receive
    repeat' first | with_reducible apply kSocketWait | with_reducible exact count | kk_walk
  unfold Vsock.resumeTransfer
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible exact receive | kk_walk

theorem kResumeSend {t : Tid} {base : KernelData} (it : SocketTransfer) (intr : Bool) :
    Safe t base (Vsock.resumeTransfer it true intr) := by
  have broken (n flags) : Safe t base (Stream.brokenPipe n flags) := by
    unfold Stream.brokenPipe
    repeat' kk_walk
  have dropped {α : Type} {op : SysM α} (keeps : Safe t base op) : Safe t base (discard op) := by
    show Safe t base (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | kk_walk
  have peek (m) : Safe t base (peekAnswers m) := by unfold peekAnswers; repeat' kk_walk
  have gather (buffers n) : Safe t base (Message.gather buffers n) := by
    unfold Message.gather
    repeat' first | with_reducible exact peek _ | with_reducible apply dropped | kk_walk
  have send : Safe t base (Vsock.send it) := by
    unfold Vsock.send
    have emit (id out) : Safe t base (Network.emit id out) := by rintro _ _ _ h ⟨⟩; exact h
    repeat' first | with_reducible apply broken | with_reducible apply gather
                  | with_reducible apply emit | with_reducible apply kSocketWait | kk_walk
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible exact send | kk_walk


/-- The pipe passes (lean-x86): the reply's count, its bound, a discarded copy,
and the write pass's failure choice. -/
private theorem pipeCount {t : Tid} {base : KernelData} : Safe t base readCount := by unfold readCount; repeat' kk_walk

private theorem pipeDrop {t : Tid} {base : KernelData} {α : Type} {op : SysM α} (keeps : Safe t base op) : Safe t base (discard op) := by
  show Safe t base (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | kk_walk

private theorem pipeOfCount {t : Tid} {base : KernelData} (available n : Nat) : Safe t base (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' kk_walk

private theorem pipePeek {t : Tid} {base : KernelData} (n : Nat) : Safe t base (peekAnswers n) := by unfold peekAnswers; repeat' kk_walk

private theorem pipeWriteChoice {t : Tid} {base : KernelData} (chunks : Nat) : Safe t base (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | kk_walk

set_option maxHeartbeats 1500000 in
theorem kResumePipeWrite {t : Tid} {base : KernelData} (file : OpenFileId) (buffers : List UserBuffer)
    (n written : Nat) : Safe t base (Pipe.resumeWrite file buffers n written) := by
  have discardAnswer : Safe t base (discard readAnswer) := by
    rintro ⟨k, answers, ev, g, cpu⟩ _ _ h run
    cases answers <;> cases run; exact h
  have pass (opened id first) : Safe t base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers n written first) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
    repeat' first | with_reducible exact pipeCount | with_reducible apply pipeOfCount | with_reducible apply pipeWriteChoice | with_reducible apply pipeDrop | with_reducible exact discardAnswer | kk_walk
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply pass | kk_walk

end KillResume

/-! ## One resumed body -/

open KillResume in
theorem memory_keep {t : Tid} {base k u : KernelData} (h : KillKeep base k t ∧ Procs.TaskLeaders k)
    (frame : Procs.MemoryFrame k u) : KillKeep base u t ∧ Procs.TaskLeaders u := by
  cases frame
  exact kept_tables h rfl rfl

open KillResume in
theorem wait_keep {t : Tid} {base : KernelData} {c last : Context} {target status usage out}
    (prior : KillKeep base c.kernel t ∧ Procs.TaskLeaders c.kernel) (open_ : GroupOpen c.kernel t)
    (ran : (Wait4.resume target status usage).run c = .ok (out, last)) :
    KillKeep base last.kernel t ∧ Procs.TaskLeaders last.kernel := by
  cases Procs.WaitCall.scan ran with
  | unchanged v same => exact same ▸ prior
  | parked blockRun => exact kept_setter prior (SetterFrame.blocking _ blockRun)
  | reaped v caller pid g usage _ group _ zombie copies =>
    obtain ⟨kk, ld⟩ := reap_keep (caller := caller.process) (usage := usage) prior.2 open_ group zombie
    exact memory_keep ⟨prior.1.trans kk, ld⟩ copies

open KillResume in
theorem body_keep {t : Tid} {base : KernelData} {tid task e wait body} {c mid : Context} {out}
    (gate : GateWait wait) (pick : Resume.ChosenBody tid task e wait body)
    (prior : KillKeep base c.kernel t ∧ Procs.TaskLeaders c.kernel) (ready : MaskSteps.ReadyRows c.kernel)
    (open_ : GroupOpen c.kernel t) (ran : body.run c = .ok (out, mid)) :
    KillKeep base mid.kernel t ∧ Procs.TaskLeaders mid.kernel := by
  cases wait <;> try exact False.elim gate
  case socket w =>
    cases w <;> try exact False.elim gate
    rename_i w
    cases w with
    | connect => cases pick <;> rename_i eq <;> cases eq <;>
        exact kept_setter prior (SetterFrame.VsockCall.resume _ _ ran)
    | send => cases pick <;> rename_i eq <;> cases eq <;> exact (kResumeSend _ _ ⟨prior, ready⟩ ran).1
    | receive => cases pick <;> rename_i eq <;> cases eq <;> exact (kResumeReceive _ _ ⟨prior, ready⟩ ran).1
  case pipeRead | pipeReadv =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact kept_setter prior (SetterFrame.PipeIO.interrupt_read _ ran)
    | retry eq => cases eq; exact kept_setter prior (SetterFrame.PipeIO.resume_read _ _ _ ran)
  case pipeWrite | pipeWritev =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact kept_setter prior (SetterFrame.PipeIO.interrupt_write _ _ ran)
    | retry eq => cases eq; exact (kResumePipeWrite _ _ _ _ ⟨prior, ready⟩ ran).1
  case child =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; cases ran; exact prior
    | retry eq => cases eq; exact wait_keep prior open_ ran
  case pause => cases pick <;> rename_i eq <;> cases eq <;> cases ran <;> exact prior
  case sleep =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact kept_setter prior (SetterFrame.ClockRead.sleep_interrupt _ ran)
    | retry eq => cases eq; exact kept_setter prior (SetterFrame.ClockRead.sleep_resume _ ran)

theorem view_of_fields {x y : Task} (proc : y.process = x.process) (work : y.exitWork = x.exitWork)
    (pend : y.pendingSignals = x.pendingSignals) (wake : y.sharedSignalWake = x.sharedSignalWake)
    (blocked : y.blockedSignals = x.blockedSignals) : taskSignalView y = taskSignalView x := by
  unfold taskSignalView
  rw [proc, work, pend, wake, blocked]

open KillResume in
theorem traced_keep {t : Tid} {base k u : KernelData} {tid : Tid} {task : Task} {e wait}
    (prior : KillKeep base k t ∧ Procs.TaskLeaders k) (masks : MaskSteps.Rows k)
    (ready : Files.DeliveryReady k) (socks : OnlyVsockSockets k) (open_ : GroupOpen k t)
    (row : k.task? tid = some task) (phase : task.phase = .blocked e wait) (gate : GateWait wait)
    (trace : Resume.RetryTrace k u tid task e wait) : KillKeep base u t := by
  cases trace with
  | @intro body c mid out committed es pick src ran rec release =>
    have work : ({task with phase := .syscall e} : Task).exitWork = task.exitWork := by
      simp [Task.exitWork, phase]
    have start : KillKeep base (Resume.started k tid task e) t ∧
        Procs.TaskLeaders (Resume.started k tid task e) :=
      kept_setter prior (setter_setTask (.of_tables (k := k) (u := {k with current := some tid}) rfl rfl) row
        (view_of_fields (y := {task with phase := .syscall e}) rfl work rfl rfl rfl))
    have openStart : GroupOpen (Resume.started k tid task e) t :=
      (GroupOpen.of_tables (u := {k with current := some tid}) rfl rfl open_).setTask row rfl
    have initialMasks : MaskSteps.Rows (Resume.started k tid task e) := by
      apply (masks.tables (u := {k with current := some tid}) rfl rfl).set row
      exact ⟨id, (fun _ => by simp [Task.exitWork, phase]), fun _ _ mem _ => mem⟩
    have prepared : Files.DeliveryReady c.kernel := src ▸
      (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) row ready
    have acted := body_keep gate pick (src ▸ start) ⟨src ▸ initialMasks, prepared⟩ (src ▸ openStart) ran
    have recorded : KillKeep base committed t := by
      cases rec with
      | returns tid' task' value current hit =>
        -- `Recorded.returns` has no phase premise; the caller is not exiting by
        -- `returns_live`, as the started task is not (as in ResumeOthersProof).
        have live := LinuxLemmas.ResumeCurrent.returns_live gate pick.chosen (fun t' sel => by
          rw [src] at sel
          have now : (Resume.started k tid task e).currentTask? = some {task with phase := .syscall e} := by
            unfold KernelData.currentTask?
            simp [Resume.started, task?_setTask]
          cases now.symm.trans sel
          rfl) ran
        have alive : task'.exitWork = none := live task' (by
          unfold KernelData.currentTask?
          change mid.kernel.current.bind mid.kernel.task? = _
          rw [current]
          exact hit)
        have work' : (Resume.returnedTask task' e wait value).exitWork = task'.exitWork := by
          rw [alive]
          unfold Resume.returnedTask Task.exitWork
          cases Errno.restartCode? value <;> rfl
        exact (kept_setter acted (setter_setTask (.refl _) hit (view_of_fields (y := Resume.returnedTask task' e wait value) rfl work' rfl rfl rfl))).1
      | blocked | exits => exact acted.1
    let final := {committed with current := Resume.restoredSelection k committed out}
    have license := (privconst% ProvableZdr.Gate.Proof.Machine.Fields.MasksResume
      ProvableZdr.Gate.Proof.MaskSteps.release_ok) gate pick prepared (src ▸ socks) ran
    have moved : Resume.ReleaseOk wait.references final :=
      (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.ReleaseOk.moved) license
        (by cases rec <;> rfl) (by cases rec <;> rfl)
    have order : Resume.ReleaseOk (wait.releaseOrder final.openFileHeld) final := by
      rcases moved with vsock | plain
      · exact .inl vsock
      · exact .inr (fun f mem => plain f
          ((privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.releaseOrder_sub) gate _ mem))
    have quiet := Resume.releaseMany order release
    exact recorded.trans (KillKeep.of_setter (.of_tables (k := committed) quiet.tasks quiet.processes))

/-! ## The resume edge -/

/-- A resume edge keeps the kill obligation of every child. -/
theorem resume_keep {h : List Edge} {s u : KernelState} {es owner answers} {t : Tid} (held : Held h s)
    (step : Engine.step P s (.resume owner answers) = .next u es) : KillKeep s.external u.external t := by
  have mi := held.1
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨v, last, body, kernel⟩ := Resume.run_value ran
  change KillKeep s.external r.kernel t
  rw [kernel]
  unfold Syscalls.resume at body
  refine Installs.retry_fields (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
    (Q := fun k => KillKeep s.external k t) (fun g id start count perm kind held => ?_)
    (fun held run => ?_) ⟨.refl _, mi.sockets⟩ body
  · refine ⟨held.1.trans (Quiet.grow g id start count perm kind), ?_⟩
    unfold StackGrowth.grow
    split <;> exact held.2
  · unfold withDriverReleaseOnCompletion at run
    have tail := Transfers.run_get_bind run
    split at tail
    rotate_left
    · cases tail
    obtain ⟨value, mid, act, tail⟩ := run_bind_ok tail
    have prior := KillResume.kept_tables (t := t) ⟨KillKeep.refl s.external t, facts.leaders⟩
      held.1.tasks held.1.processes
    have masks := (MaskSteps.Rows.of_fields mi.masks).tables held.1.tasks held.1.processes
    have safe := (Handled.of_quiet held.1).ready ready
    have waits := facts.waits.of_tasks held.1.tasks
    have open_ := GroupOpen.of_tables (t := t) held.1.tasks held.1.processes (GroupOpen.of_valid facts.tasks)
    obtain ⟨task, e, w, found, phase, _, _, trace⟩ := Resume.resumeStep_trace safe held.2 (waits owner) act
    have done_ := traced_keep prior masks safe held.2 open_ found phase (waits owner _ _ _ found phase) trace
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_, c, sweep, fin⟩ := run_bind_ok tail
      cases fin
      have quiet := Resume.Quiets.driver _ sweep
      exact done_.trans (KillKeep.of_setter (.of_tables quiet.tasks quiet.processes))
    · cases tail; exact done_

set_option quotPrecheck false
local notation "KillCall" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall

/-- KernelStop's `ParentWaitArgs` names the call of every blocked PID 1 wait; none is `kill` (62).
(The parent's `noBlockedKill_of_stop`.) -/
theorem pid1_noBlockedKill {h : List Edge} {s : KernelState} (stop : Extra.KernelStop h s)
    (ctx : Coverage.Pid1Ctx s) :
    ∀ t e w, s.external.task? pid1 = some t → t.phase = .blocked e w →
      (Engine.syscallNumber e.context).toNat ≠ 62 := by
  intro t e w found phase bad
  by_cases isSend : ∃ it, w = .socket (.vsock (.send it))
  · obtain ⟨it, rfl⟩ := isSend
    have one := ctx.blocked_send_number found phase
    omega
  have args := stop.pid1WaitArgs found phase
  have nr : Engine.syscallNumber e.context = 62 := BitVec.eq_of_toNat_eq bad
  cases w <;> simp_all [Extra.KernelStop.ParentWaitArgs]
  all_goals repeat' first | split at args | contradiction | simp_all

/-- The observed call of a resume edge is the resumed task's saved call, never PID 1's `kill`.
(The parent's `killCall_resume`.) -/
theorem resume_noKillCall {s u : KernelState} {es : List Event} {owner : Tid} {answers} (tid : Tid)
    (noBlockedKill : ∀ t e w, s.external.task? pid1 = some t → t.phase = .blocked e w →
      (Engine.syscallNumber e.context).toNat ≠ 62) :
    KillCall tid ⟨s, .resume owner answers, u, es⟩ = false := by
  change (Edge.call ⟨s, .resume owner answers, u, es⟩).any _ = false
  unfold Edge.call
  cases ht : s.external.task? owner with
  | none => simp [ht]
  | some t =>
    cases ph : t.phase <;> simp only [ht, ph, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
      Option.any_none, Option.pure_def, Option.any_some] <;> try rfl
    rename_i e w
    cases hc : owner == pid1
    · simp
    · have same : owner = pid1 := beq_iff_eq.mp hc
      subst same
      have ne := noBlockedKill t e w ht ph
      simp [ne]

theorem resume_killStep {h : List Edge} {s u : KernelState} {owner answers es tid} (held : Held h s)
    (step : Engine.step P s (.resume owner answers) = .next u es) :
    KillStep ⟨s, .resume owner answers, u, es⟩ tid :=
  KillStep.of_keep (resume_keep held step)
    (resume_noKillCall tid (pid1_noBlockedKill held.2.stop held.1.pid1Ctx))

end ProvableZdr.Gate.Proof.KfSigkill
