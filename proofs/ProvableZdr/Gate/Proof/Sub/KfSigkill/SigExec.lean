import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigIO
import ProvableZdr.Gate.Proof.Machine.ChildExecve
import ProvableZdr.Gate.Proof.Machine.Quiet.ExitCleanupFrame
import ProvableZdr.Gate.Proof.Machine.Fields.MasksDeparted
import ProvableZdr.Gate.Proof.Files.ExitMemory

/-! # `SigStep` through execve (59)

The caller is alone in its group and is the group's leader, so `execute` never queues peer exits
and `complete` keeps the caller's TID. The walk state is `IOBase` from the handler's start
kernel: before the point of no return only the caller's row changes (rseq refresh); `complete`
retags the caller's row, runs exit cleanup (memory stores and futex wakes, which only move a
waiter from `.blocked` to `.parked`), clears the caller's rseq and robust words, and then either
installs the new image (the caller's signal view and its group's are kept) or ends the caller's
group with `SIGSEGV` (`Exit.fatal`, from a kernel ready for default delivery). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Gate.Proof ProvableZdr.Gate.Proof.Files.WriteActions Walk Execs

namespace SigExec
variable {owner : Tid} {origin : KernelData}

/-- Default actions survive a group update that keeps every action. -/
private theorem actions_modifyProcess {k : KernelData} (ready : Files.defaultActions k) (pid : ProcessId)
    (g : Process → Process) (keep : ∀ p sig, (g p).action sig = p.action sig) :
    Files.defaultActions (k.modifyProcess pid g) := by
  intro q p got sig
  rw [SigStep.process?_modifyProcess'] at got
  split at got
  · obtain ⟨p0, hit, rfl⟩ := Option.map_eq_some_iff.mp got
    rw [keep]
    exact ready _ p0 hit sig
  · exact ready q p got sig

/-- A replacement of the owner's row keeping its signal view. -/
private theorem setView {k : KernelData} (b : IOBase owner origin k) {t : Task}
    (hit : k.task? owner = some t) (next : Task) (view : taskSignalView next = taskSignalView t) :
    IOBase owner origin (k.setTask owner next) := by
  refine ⟨b.step.trans (SigStep.of_setter_owner (SigStep.setter_setTask hit next view)
    (OthersWait.setOwner k next)), ?_⟩
  rcases b.cur with h | ⟨h, ready⟩
  · exact .inl h
  · refine .inr ⟨h, ready.root, ?_, ready.actions⟩
    have pr : next.process = t.process := congrArg Prod.fst view
    rw [task?_setTask]
    split
    · rename_i eq
      subst eq
      have init := ready.init
      rw [hit] at init
      simpa only [Option.map_some, pr] using init
    · exact ready.init

/-- A futex wake by exit cleanup moves a waiter from `.blocked` to `.parked`. -/
private theorem wakeBase {k : KernelData} (b : IOBase owner origin k) (tid : Tid) :
    IOBase owner origin ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.wakeWaiter))))
  refine ⟨b.step.trans (SigStep.modifyTask_view k tid _ ?_ ?_), ?_⟩
  · intro t
    split
    · rename_i was
      simp only [taskSignalView, Task.exitWork, was]
    · rfl
  · intro t e w h
    split at h
    · cases h
    · exact h
  · rcases b.cur with h | ⟨h, ready⟩
    · exact .inl h
    · refine .inr ⟨h, ready_modifyTask ready tid _ ?_⟩
      intro t
      split <;> rfl

private theorem wakeView (k : KernelData) (tid : Tid) :
    SetterFrame k ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.wakeWaiter))))
  refine SigStep.setter_modifyTask k tid _ fun t => ?_
  split
  · rename_i was
    simp only [taskSignalView, Task.exitWork, was]
  · rfl

/-- The cleanup walk state: the walk state of the handler, and every signal view of `base`. -/
private structure CleanBase (owner : Tid) (origin base u : KernelData) : Prop where
  io : IOBase owner origin u
  frame : SetterFrame base u

private instance (owner : Tid) (origin base : KernelData) :
    Quiet.ExitCleanup.Operations (CleanBase owner origin base) where
  stores {k u} h e := by
    have fr := Procs.MemoryFrame.of_stores e
    cases fr
    exact ⟨h.io.tables rfl rfl rfl rfl, h.frame.trans (SetterFrame.of_tables rfl rfl)⟩
  wake tid h := ⟨wakeBase h.io tid, h.frame.trans (wakeView _ tid)⟩

/-- `clearUnkillable` touches only PID 1's group, outside its signal view and actions. -/
private theorem clearBase {k : KernelData} (b : IOBase owner origin k) (pid : ProcessId) :
    IOBase owner origin (k.clearUnkillable pid) := by
  unfold KernelData.clearUnkillable
  split
  · refine ⟨b.step.trans (SigStep.modifyProcess_view k pid _ fun _ => rfl), ?_⟩
    rcases b.cur with h | ⟨h, ready⟩
    · exact .inl h
    · exact .inr ⟨h, ready.root, ready.init, actions_modifyProcess ready.actions _ _ fun _ _ => rfl⟩
  · exact b

/-- A loader death after the point of no return ends the owner's group with `SIGSEGV`. -/
private theorem fatal (file : FileId) :
    IoKeeps owner origin ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file) := by
  intro c last out b ran
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  intro ran
  obtain ⟨running, c1, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, isCurrent⟩ := run_getCurrentTask gotTask
  rw [eq1] at ran
  obtain ⟨_, c2, logged, ran⟩ := run_bind_ok ran
  cases logged
  obtain ⟨_, c3, cleared, ran⟩ := run_bind_ok ran
  cases cleared
  obtain ⟨tid, cur⟩ : ∃ tid, c.kernel.current = some tid := by
    cases h : c.kernel.current with
    | none => simp [KernelData.currentTask?, h] at isCurrent
    | some tid => exact ⟨tid, rfl⟩
  have b3 := clearBase b running.process
  have cur3 : (c.kernel.clearUnkillable running.process).current = some tid := by
    unfold KernelData.clearUnkillable; split <;> exact cur
  obtain ⟨_, ready3⟩ := b3.selected cur3
  exact IoKeeps.fatal (status := .killed Signal.SIGSEGV true) b3 ready3 ⟨by decide, by decide⟩ ran

private theorem group_read {c l : Context} {p : Process} (ran : getProcess.run c = .ok (p, l)) :
    c.kernel.currentProcess? = some p := by
  unfold getProcess at ran
  have ran := Transfers.run_get_bind ran
  split at ran
  · cases ran; assumption
  · contradiction

set_option maxHeartbeats 3200000 in
/-- Exec completion by the leader of a single-thread group. -/
theorem complete {ctx last : Context} {work : PendingExec} {out : Outcome} {task : Task} {entry}
    (b : IOBase owner origin ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some owner) (found : ctx.kernel.task? owner = some task)
    (phase : task.phase = .syscall entry) (leader : task.process.leaderTid = owner)
    (ran : (Execve.complete work).run ctx = .ok (out, last)) : SigStep owner origin last.kernel := by
  unfold Execve.complete at ran
  obtain ⟨caller, c1, gotCurrent, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, selected⟩ := run_getCurrent gotCurrent
  rw [eq1] at ran
  clear eq1 gotCurrent c1
  obtain rfl : owner = caller := Option.some.inj (current.symm.trans selected)
  obtain ⟨running, c2, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, cur⟩ := run_getCurrentTask gotTask
  rw [eq2] at ran
  clear eq2 gotTask c2
  obtain rfl : task = running := by
    simpa [KernelData.currentTask?, current, found] using cur
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  have ran := Walk.run_unless ran
  simp only [leader, beq_self_eq_true, ite_true] at ran
  obtain ⟨_, c3, set, ran⟩ := run_bind_ok ran
  cases set
  obtain ⟨_, c4, cleaned, ran⟩ := run_bind_ok ran
  -- The retagged row: the caller's TID is kept, its group loses its leader-exit bookkeeping.
  let k := ctx.kernel.modifyProcess task.process fun p => {p with exitedLeader := none, signalTarget := none}
  have start {c : Context}
      (run : (Exit.cleanup owner task (Exit.mmShared c.kernel owner task)).run c = .ok ((), c4))
      (tasks : c.kernel.tasks = (k.tasks.erase owner).insert owner {task with threadOrder := 0})
      (groups : c.kernel.processes = k.processes) (sel : c.kernel.current = some owner)
      (host : c.kernel.hostFacts = ctx.kernel.hostFacts) :
      ∃ base, CleanBase owner origin base c4.kernel ∧ base.task? owner = some {task with threadOrder := 0} := by
    have lookup (id : Tid) :
        c.kernel.task? id = if owner = id then some {task with threadOrder := 0} else ctx.kernel.task? id := by
      simp only [KernelData.task?, tasks, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
        Std.TreeMap.getElem?_erase, tid_compare_eq]
      split <;> rfl
    have procs (q : ProcessId) : c.kernel.process? q = k.process? q := by
      simp only [KernelData.process?, groups]
    have fr : SetterFrame ctx.kernel c.kernel := by
      refine ⟨fun q => ?_, fun q => ?_⟩
      · rw [lookup]
        split
        · rename_i eq; subst eq; simp only [found, Option.map_some]; rfl
        · rfl
      · rw [procs, SigStep.process?_modifyProcess']
        split
        · rename_i eq; subst eq; cases ctx.kernel.process? task.process <;> rfl
        · rfl
    have waits : OthersWait owner ctx.kernel c.kernel :=
      OthersWait.of_rows fun q ne => by rw [lookup, if_neg (Ne.symm ne)]
    suffices b3 : IOBase owner origin c.kernel from
      ⟨c.kernel, Quiet.ExitCleanup.cleanup (I := CleanBase owner origin c.kernel) _ _ _ ⟨b3, .refl _⟩ run,
        by rw [lookup, if_pos rfl]⟩
    refine ⟨b.step.trans (SigStep.of_setter_owner fr waits), .inr ⟨sel, ?_⟩⟩
    obtain ⟨_, ready⟩ := b.selected current
    refine ⟨host ▸ ready.root, ?_, ?_⟩
    · rw [lookup]
      split
      · rename_i eq; subst eq
        have init := ready.init
        rw [found] at init
        exact init
      · exact ready.init
    · intro q p got sig
      rw [procs] at got
      exact actions_modifyProcess ready.actions task.process
        (fun p => {p with exitedLeader := none, signalTarget := none}) (fun _ _ => rfl) q p got sig
  obtain ⟨base, b4, row3⟩ := start cleaned rfl rfl rfl rfl
  have socks4 : OnlyVsockSockets c4.kernel :=
    Files.exit_cleanup_protocols _ _ _ (by exact fun id sock got => sockets id sock got) cleaned
  obtain ⟨_, c5, modded, ran⟩ := run_bind_ok ran
  obtain ⟨tid', task4, cur4, found4, kernel5⟩ := run_modifyCurrentTask modded
  obtain ⟨eq4, _⟩ := b4.io.selected cur4
  subst tid'
  have view4 : taskSignalView task4 = taskSignalView task := by
    have h := b4.frame.tasks owner
    rw [found4, row3] at h
    exact Option.some.inj h
  have work4 : task4.exitWork = none := by
    rw [show task4.exitWork = task.exitWork from congrArg (fun v => v.2.1) view4]
    simp only [Task.exitWork, phase]
  have b5 : IOBase owner origin c5.kernel := by
    rw [kernel5]; exact setView b4.io found4 _ rfl
  have socks5 : OnlyVsockSockets c5.kernel := by
    rw [kernel5]; exact fun id sock got => socks4 id sock got
  have found5 : c5.kernel.task? owner = some (Rseq.clear {task4 with robustHead := 0, clearChildTid := 0}) := by
    rw [kernel5, task?_setTask, if_pos rfl]
  cases work with
  | killed file _ => exact (fatal file b5 ran).step
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed, c6, asked, ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact (fatal file (same6 ▸ b5) ran).step
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ran
      have ran := Transfers.run_get_bind ran
      obtain ⟨files, c7, gotTable, ran⟩ := run_bind_ok ran
      obtain ⟨eq7, tabled⟩ := Transfers.run_getFileTable gotTable
      rw [eq7] at ran
      obtain ⟨proc, c8, gotProc, ran⟩ := run_bind_ok ran
      have same8 := reads_getProcess gotProc
      obtain ⟨cur9, c9, gotCur, ran⟩ := run_bind_ok ran
      obtain ⟨eq9, isCurrent9⟩ := run_getCurrentTask gotCur
      obtain ⟨uc10,c10,liftedc10,ran⟩ := run_bind_ok ran
      have released := KernelData.releaseDepartedE_of_ok (run_liftM_gap_ok liftedc10).1
      obtain ⟨_,c10',setRunc10,tailc10⟩ := run_bind_ok ran
      rw [setReleased_run] at setRunc10
      cases setRunc10
      cases tailc10
      have b6 : IOBase owner origin c6.kernel := same6 ▸ b5
      have socks6 : OnlyVsockSockets c6.kernel := same6 ▸ socks5
      have row6 := same6 ▸ found5
      have sel6 : c6.kernel.current = some owner := by
        rw [same6, kernel5]; exact cur4
      have task9 := isCurrent9
      rw [same8] at task9
      simp only [KernelData.currentTask?, sel6, Option.bind_some, row6, Option.some.injEq] at task9
      subst cur9
      have process := group_read gotProc
      simp only [KernelData.currentProcess?, KernelData.currentTask?, sel6, Option.bind_some, row6] at process
      have process' : c6.kernel.process? task.process = some proc := by
        rw [← show task4.process = task.process from congrArg Prod.fst view4]; exact process
      have post {B u : KernelData} {es} {new : Task} {group : Process}
          (tasks : B.tasks = c6.kernel.tasks.insert owner new)
          (groups : B.processes = c6.kernel.processes.insert task.process group)
          (view : taskSignalView new =
            taskSignalView (Rseq.clear {task4 with robustHead := 0, clearChildTid := 0}))
          (gview : processSignalView group = processSignalView proc) (socks : OnlyVsockSockets B)
          (run : B.releaseDepartedE [task] = .ok (u, es)) : SigStep owner origin u := by
        have lookup (id : Tid) : B.task? id = (c6.kernel.setTask owner new).task? id := by
          simp only [KernelData.task?, tasks]; rfl
        have procs (q : ProcessId) :
            B.process? q = if task.process = q then some group else c6.kernel.process? q := by
          letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
          simp only [KernelData.process?, groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
            Std.compare_eq_iff_eq]
        have fr : SetterFrame c6.kernel B := by
          refine ⟨fun q => ?_, fun q => ?_⟩
          · rw [lookup]; exact (SigStep.setter_setTask row6 new view).tasks q
          · rw [procs]
            split
            · rename_i eq; subst eq; rw [process']; simp only [Option.map_some, gview]
            · rfl
        have waits : OthersWait owner c6.kernel B :=
          OthersWait.of_rows fun q ne => by rw [lookup, task?_setTask, if_neg (Ne.symm ne)]
        obtain ⟨ts, gs⟩ := MaskSteps.releaseDeparted socks run
        exact b6.step.trans ((SigStep.of_setter_owner fr waits).trans (SigStep.of_tables ts gs))
      apply post (run := released)
      · rfl
      · rfl
      · unfold taskSignalView
        exact Prod.ext rfl (Prod.ext work4.symm rfl)
      · rfl
      · exact fun id sock hit => socks6 id sock hit

set_option maxHeartbeats 3200000 in
/-- The walk of `Execve.execute` from `k0`: before the point of no return only the caller's rseq
flag changes, and the caller has no peers, so `complete` runs at once. -/
theorem execute {k0 : KernelData} {task : Task} {raw : RawArguments} {entry}
    (ready : Files.DeliveryReady k0) (sockets : OnlyVsockSockets k0)
    (current : k0.current = some owner) (found : k0.task? owner = some task)
    (phase : task.phase = .syscall entry) (leader : task.process.leaderTid = owner)
    (alone : ∀ q t, k0.task? q = some t → t.process = task.process → q = owner) :
    Outcomes (fun g => g = k0) (fun _ g => SigStep owner k0 g) (Execve.execute raw) := by
  let cleared := k0.setTask owner (LinuxLemmas.Execve.limitCleared task)
  have b1 : IOBase owner k0 (k0.setTask owner (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
    setView (IOBase.start current ready) found _ rfl
  have b1L : IOBase owner k0 (cleared) :=
    setView (IOBase.start current ready) found _ rfl
  have ret0 : ∀ g, g = k0 → SigStep owner k0 g := fun _ eq => eq ▸ SigStep.refl _ _
  have ret1 : ∀ g, g = k0.setTask owner (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → SigStep owner k0 g :=
    fun _ eq => eq ▸ b1.step
  have retL (_ : task.credentials.processLimitFlag = .possible) : ∀ g, g = cleared → SigStep owner k0 g :=
    fun _ eq => eq ▸ b1L.step
  have currentTask0 : ∀ g, g = k0 → g.currentTask? = some task := by
    rintro g rfl
    simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = k0.setTask owner (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → g.current = some owner := by
    rintro g rfl
    exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = k0.setTask owner (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (fun _ g => SigStep owner k0 g) (Execve.complete work) := by
    intro ctx last out eq1 ran
    have found1 : (k0.setTask owner (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? owner =
        some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      rw [task?_setTask, if_pos rfl]
    exact complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (eq1 ▸ b1)
      (by rw [eq1]; exact fun id sock hit => sockets id sock hit)
      (by rw [eq1]; exact current) (eq1 ▸ found1) phase leader ran
  have peersEmpty : ((k0.threadsInOrder task.process).filter (fun x => x.1 != owner)).isEmpty =
      true := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    rintro ⟨a, b⟩ mem
    unfold KernelData.threadsInOrder at mem
    obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
    have was : k0.task? a = some b := by
      simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    have same : b.process = task.process := by simpa using grouped
    simp [alone a b was same]
  intro ctx last out start ran
  exact Outcomes.execute (T := fun _ g => SigStep owner k0 g) (raw := raw) current found peersEmpty
    (fun _ => ret0) (fun p _ => retL p) (fun _ => ret1) leaf start ran

end SigExec

/-- execve (59) by the leader of a single-thread group, from a syscall entry, with only vsock
sockets and default delivery ready: a `SigStep` for the caller. -/
theorem handler_59_sig {owner : Tid} {k : KernelData} {raw answers cpu r} {task : Task} {entry}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (found : k.task? owner = some task) (phase : task.phase = .syscall entry)
    (leader : task.process.leaderTid = owner)
    (alone : ∀ q t, k.task? q = some t → t.process = task.process → q = owner)
    (ran : Syscalls.execute k 59 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  apply sig_dispatch (handler := fun raw => growingStacks (Execve.execute raw)) rfl _ ran
  intro last out body
  refine retry_exit (P := fun g => Quiet k g ∧ OnlyVsockSockets g) (Q := fun _ g => SigStep owner k g)
    ?_ ?_ ⟨.refl _, sockets⟩ body
  · intro g id start count perm kind held
    refine ⟨held.1.trans (Quiet.grow g id start count perm kind), ?_⟩
    unfold StackGrowth.grow
    split <;> exact held.2
  · intro ctx last v held run
    obtain ⟨quiet, socks⟩ := held
    have lookup (x : Tid) : ctx.kernel.task? x = k.task? x := by
      simp only [KernelData.task?, quiet.tasks]
    have step := SigExec.execute ((Handled.of_quiet quiet).ready ready) socks
      (quiet.current.trans selected) ((lookup _).trans found) phase leader
      (fun q t got same => alone q t ((lookup q).symm.trans got) same) rfl run
    exact (SigStep.of_tables quiet.tasks quiet.processes).trans step

end ProvableZdr.Gate.Proof.KfSigkill
