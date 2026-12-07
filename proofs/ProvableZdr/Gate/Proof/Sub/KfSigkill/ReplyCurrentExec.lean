import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentWalk
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentExit

/-! # `ResumeKillStep` through a child's `execve` (59)

Copy of the parent's `PubExec.lean` (itself a copy of `MaskSteps.Exec.execve_rows` and
`MaskSteps.Exec.complete`) with `ResumeKillStep tgt base` in place of `Frame.Publication.Rows base`. The
new image keeps the caller's group and exit work; a loader death is `Exit.fatal` of the group with a
SIGSEGV status (`Safe.fatal`, which needs the child `tgt` to lead its group: `lead`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk Execs

abbrev ExecStateR (tgt : Tid) (base k : KernelData) := ResumeKillStep tgt base k ∧ GateWaits k

private theorem before_cleanup {tgt : Tid} {base k u : KernelData} {tid : Tid} {task : Task} {entry}
    (h : ExecStateR tgt base k) (found : k.task? tid = some task) (phase : task.phase = .syscall entry)
    (tasks : u.tasks = (k.tasks.erase tid).insert tid {task with threadOrder := 0})
    (groups : u.processes = k.processes) :
    ExecStateR tgt base u ∧ u.task? tid = some {task with threadOrder := 0} := by
  have lookup (id : Tid) : u.task? id = if tid = id then some {task with threadOrder := 0} else k.task? id := by
    simp only [KernelData.task?,tasks,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
      Std.TreeMap.getElem?_erase,tid_compare_eq]
    split <;> rfl
  refine ⟨⟨?_, ?_⟩, by simp only [lookup,ite_true]⟩
  · refine h.1.trans (ResumeKillStep.of_views
      (fun p hit => ⟨p, by simpa only [KernelData.process?, groups] using hit, rfl, rfl⟩) ?_)
    rw [lookup]
    split
    · rename_i same; subst same; simp [found, Task.exitWork]
    · rfl
  · intro id t e w hit ph
    rw [lookup] at hit
    split at hit
    · subst id; cases hit; change task.phase = _ at ph; rw [phase] at ph; cases ph
    · exact h.2 _ _ _ _ hit ph

private theorem built {tgt : Tid} {base k u : KernelData} {tid task fresh pid p group}
    (h : ResumeKillStep tgt base k) (row : k.task? tid = some task) (hit : k.process? pid = some p)
    (tasks : u.tasks = k.tasks.insert tid fresh) (groups : u.processes = k.processes.insert pid group)
    (step : fresh.process = task.process) (work : fresh.exitWork = task.exitWork)
    (rel : p.groupExit = group.groupExit ∧ p.leaderExitStatus = group.leaderExitStatus) : ResumeKillStep tgt base u := by
  have m := h.trans (ResumeKillStep.set row fresh step work)
  refine m.trans (ResumeKillStep.of_views (fun g got => ?_) ?_)
  rotate_left
  · simp only [KernelData.task?, tasks]
    rfl
  · letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
    simp only [KernelData.process?,groups,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
      Std.compare_eq_iff_eq] at got
    split at got
    · rename_i same; subst same; cases got; exact ⟨p, hit, rel.1, rel.2⟩
    · refine ⟨g, ?_, rfl, rfl⟩
      show k.process? _ = some g
      simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got

private theorem fatal {tgt : Tid} {base : KernelData} (lead : LeaderT tgt base) {ctx last : Context} {file : FileId} {out : Outcome} {tid : Tid}
    {cur : Task} (m : ResumeKillStep tgt base ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some cur)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out, last)) : ResumeKillStep tgt base last.kernel := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  intro ran
  obtain ⟨running, c1, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, isCurrent⟩ := run_getCurrentTask gotTask
  rw [eq1] at ran
  obtain rfl : cur = running := by
    simpa [KernelData.currentTask?, current, found] using isCurrent
  obtain ⟨_, c2, logged, ran⟩ := run_bind_ok ran
  cases logged
  obtain ⟨_, c3, cleared, ran⟩ := run_bind_ok ran
  cases cleared
  have kept : ScheduleRows.Kept ctx.kernel (ctx.kernel.clearUnkillable cur.process) := by
    unfold KernelData.clearUnkillable
    split
    · exact (privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.modify_group) _ _ _ (fun _ => rfl)
    · exact .refl _
  have rows : ResumeKillStep tgt base (ctx.kernel.clearUnkillable cur.process) := by
    unfold KernelData.clearUnkillable
    split
    · exact m.trans (ResumeKillStep.modifyProcess _ _ (fun p => {p with unkillableCleared := true})
        (fun _ => rfl) (fun _ => rfl))
    · exact m
  have hit : (ctx.kernel.clearUnkillable cur.process).currentTask? = some cur := by
    unfold KernelData.clearUnkillable
    split <;> (change ctx.kernel.currentTask? = some cur; simp [KernelData.currentTask?, current, found])
  exact rows.trans (Safe.fatal (by decide) (leader_of rows lead)
    ((privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.Kept.ready) kept ready) ran).1

private theorem group_read {c l : Context} {p : Process} (ran : getProcess.run c = .ok (p,l)) :
    c.kernel.currentProcess? = some p := by
  unfold getProcess at ran
  have ran := Transfers.run_get_bind ran
  split at ran
  · cases ran; assumption
  · contradiction

set_option maxHeartbeats 3200000 in
private theorem complete {tgt : Tid} {base : KernelData} (lead : LeaderT tgt base) {ctx last : Context} {work : PendingExec} {out : Outcome} {tid : Tid} {task : Task} {entry}
    (h : ExecStateR tgt base ctx.kernel) (ready : Files.DeliveryReady ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (phase : task.phase = .syscall entry) (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) : ResumeKillStep tgt base last.kernel := by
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
  obtain rfl : task = running := by
    simpa [KernelData.currentTask?, current, found] using cur
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  have ran := Walk.run_unless ran
  simp only [leader, beq_self_eq_true, ite_true] at ran
  obtain ⟨_, c3, set, ran⟩ := run_bind_ok ran
  cases set
  obtain ⟨_, c4, cleaned, ran⟩ := run_bind_ok ran

  let k := ctx.kernel.modifyProcess task.process fun p => {p with exitedLeader := none, signalTarget := none}
  have mk : ExecStateR tgt base k := ⟨h.1.trans (ResumeKillStep.modifyProcess _ task.process
    (fun p => {p with exitedLeader := none, signalTarget := none}) (fun _ => rfl) (fun _ => rfl)), h.2.of_tasks rfl⟩
  have start {c : Context} (tasks : c.kernel.tasks = (k.tasks.erase tid).insert tid {task with threadOrder := 0})
      (groups : c.kernel.processes = k.processes) (selected : c.kernel.current = some tid)
      (run : (Exit.cleanup tid task (Exit.mmShared c.kernel tid task)).run c = .ok ((),c4)) :
      ResumeKillStep tgt base c4.kernel ∧ c4.kernel.current = some tid ∧ c4.kernel.task? tid = some {task with threadOrder := 0} := by
    obtain ⟨rows,atTid⟩ := before_cleanup mk (show k.task? tid = some task from found) phase tasks groups
    have frame := Procs.MemoryFrame.exitCleanup rows.2 run
    have eqs {v : KernelData} (frame : Procs.MemoryFrame c.kernel v) :
        v.current = some tid ∧ v.task? tid = some {task with threadOrder := 0} := by cases frame; exact ⟨selected,atTid⟩
    exact ⟨Rk.memory rows.1 frame,eqs frame⟩
  obtain ⟨m4,current4,row4⟩ := start rfl rfl rfl cleaned
  have at4 : Departs ctx.kernel c4.kernel := by
    refine Departs.trans ?_ (Walk.Leaves.cleanup _ _ _ cleaned)
    refine (Departs.modifyProcess ctx.kernel task.process
      (fun p => { p with exitedLeader := none, signalTarget := none })
      (fun _ => rfl) (fun _ => rfl)).trans ?_
    exact Departs.retask (ctx.kernel.modifyProcess task.process
      fun p => { p with exitedLeader := none, signalTarget := none }) tid
      { task with threadOrder := 0 } _ _ _ found
      ⟨rfl, rfl, rfl, fun _ pending => pending, fun _ waits => waits, id,
        fun w exiting => ⟨w, exiting⟩⟩ child current
      (fun none => execs_erase_isEmpty _ _ none)
  have socks4 : OnlyVsockSockets c4.kernel :=
    Files.exit_cleanup_protocols _ _ _ (by exact fun id sock got => sockets id sock got) cleaned
  obtain ⟨_, c5, modded, ran⟩ := run_bind_ok ran
  obtain ⟨tid', task4, cur4, found4, kernel5⟩ := run_modifyCurrentTask modded

  obtain rfl : tid' = tid := Option.some.inj (cur4.symm.trans current4)
  obtain rfl : task4 = {task with threadOrder := 0} := Option.some.inj (found4.symm.trans row4)
  have m5 : ResumeKillStep tgt base c5.kernel := by
    rw [kernel5]
    exact m4.trans (.set found4 _ rfl rfl)
  have at5 : Departs ctx.kernel c5.kernel := by
    rw [kernel5]
    exact at4.trans (Departs.setTask _ found4
      ⟨rfl, rfl, rfl, fun _ pending => pending, fun _ waits => waits, fun _ => rfl,
        fun w exiting => ⟨w, exiting⟩⟩ child)
  have socks5 : OnlyVsockSockets c5.kernel := by
    rw [kernel5]
    exact fun id sock got => socks4 id sock got
  have current5 : c5.kernel.current = some tid' := by rw [kernel5]; exact cur4
  have found5 : c5.kernel.task? tid' =
      some (Rseq.clear {{task with threadOrder := 0} with robustHead := 0, clearChildTid := 0}) := by
    rw [kernel5, task?_setTask, if_pos rfl]
  have ready5 := at5.ready ready
  cases work with
  | killed file _ => exact fatal lead m5 ready5 current5 found5 ran
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed, c6, asked, ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact fatal lead (same6 ▸ m5) (same6 ▸ ready5) (same6 ▸ current5) (same6 ▸ found5) ran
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

      have socks6 : OnlyVsockSockets c6.kernel := same6 ▸ socks5
      have row6 := same6 ▸ found5
      have sel6 := same6 ▸ current5
      have task9 := isCurrent9
      rw [same8] at task9
      simp only [KernelData.currentTask?,sel6,Option.bind_some,row6,Option.some.injEq] at task9
      subst cur9
      have process := group_read gotProc
      simp only [KernelData.currentProcess?,KernelData.currentTask?,sel6,Option.bind_some,row6] at process
      have post {b u : KernelData} {es} {new : Task} {group : Process}
          (tasks : b.tasks = c6.kernel.tasks.insert tid' new)
          (groups : b.processes = c6.kernel.processes.insert task.process group)
          (step : new.process = (Rseq.clear {{task with threadOrder := 0} with robustHead := 0, clearChildTid := 0}).process)
          (work : new.exitWork = (Rseq.clear {{task with threadOrder := 0} with robustHead := 0, clearChildTid := 0}).exitWork)
          (rel : proc.groupExit = group.groupExit ∧ proc.leaderExitStatus = group.leaderExitStatus)
          (socks : OnlyVsockSockets b)
          (run : b.releaseDepartedE [task] = .ok (u,es)) : ResumeKillStep tgt base u := by
        have m := built (same6 ▸ m5) row6 process tasks groups step work rel
        obtain ⟨ts,gs⟩ := MaskSteps.releaseDeparted socks run
        exact m.trans (.tables ts gs)
      apply post (run := released)
      · rfl
      · rfl
      · rfl
      · simp only [Task.exitWork, Rseq.clear, phase]
      · exact ⟨rfl, rfl⟩
      · exact fun id sock hit => socks6 id sock hit


set_option maxHeartbeats 3200000 in
private theorem execute {tgt : Tid} {base k0 : KernelData} (lead : LeaderT tgt base) {tid : Tid} {task : Task} {raw : RawArguments} {entry}
    (m : ExecStateR tgt base k0) (ready : Files.DeliveryReady k0) (sockets : OnlyVsockSockets k0)
    (current : k0.current = some tid) (found : k0.task? tid = some task)
    (phase : task.phase = .syscall entry) (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid) :
    Outcomes (fun g => g = k0) (fun _ g => ResumeKillStep tgt base g) (Execve.execute raw) := by
  let cleared := k0.setTask tid (LinuxLemmas.Execve.limitCleared task)
  have m1 : ExecStateR tgt base (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
    ⟨m.1.trans (.set found _ rfl rfl),
      m.2.setTask tid _ (fun e w ph => m.2 _ _ e w found ph)⟩
  have m1L : ExecStateR tgt base (cleared) :=
    ⟨m.1.trans (.set found _ rfl rfl),
      m.2.setTask tid _ (fun e w ph => m.2 _ _ e w found ph)⟩
  have ready1 : Files.DeliveryReady (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) := by
    refine ⟨ready.root, ?_,ready.actions⟩
    rw [task?_setTask,ite_eq_right child]
    exact ready.init
  have ready1L : Files.DeliveryReady (cleared) := by
    refine ⟨ready.root, ?_,ready.actions⟩
    rw [task?_setTask,ite_eq_right child]
    exact ready.init
  have ret0 : ∀ g, g = k0 → ResumeKillStep tgt base g := fun _ eq => eq ▸ m.1
  have ret1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → ResumeKillStep tgt base g :=
    fun _ eq => eq ▸ m1.1
  have retL (_ : task.credentials.processLimitFlag = .possible) : ∀ g, g = cleared → ResumeKillStep tgt base g :=
    fun _ eq => eq ▸ m1L.1
  have currentTask0 : ∀ g, g = k0 → g.currentTask? = some task := by
    rintro g rfl
    simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → g.current = some tid := by
    rintro g rfl
    exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (fun _ g => ResumeKillStep tgt base g) (Execve.complete work) := by
    intro ctx last out eq1 ran
    have found1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      rw [task?_setTask,ite_eq_left rfl]
    exact complete lead (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (eq1 ▸ m1) (eq1 ▸ ready1) (by rw [eq1]; exact fun id sock hit => sockets id sock hit)
      (by rw [eq1]; exact current) (eq1 ▸ found1) phase child leader ran
  have peersEmpty : ((k0.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty =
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
  exact Outcomes.execute (T := fun _ g => ResumeKillStep tgt base g) (raw := raw) current found peersEmpty
    (fun _ => ret0) (fun p _ => retL p) (fun _ => ret1) leaf start ran

theorem execve_rk {h s w answers t r} {tgt : Tid} {base : KernelData} (inv : Invariant installed h s w)
    (mi : MachineInv s) (lead : LeaderT tgt base) (m : ResumeKillStep tgt base s.external)
    (call : KernelData.PendingSyscall s.external t) (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : ResumeKillStep tgt base r.kernel := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : t ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  obtain ⟨_, alone, init, initFound, holds, differs, apart⟩ := ChildCases.childApart mi found child
  obtain ⟨index, facts⟩ := mi.procs
  have leader : call.task.process.leaderTid = t := by rw [facts.leaders t call.task found]; rfl
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  rw [number] at ran
  apply Rk.dispatch m (handler := fun raw => growingStacks (Execve.execute raw)) rfl _ ran
  intro last out body
  refine retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g) (Q := fun _ g => ResumeKillStep tgt base g)
    ?_ ?_ ⟨.refl _,mi.sockets⟩ body
  · intro g id start count perm kind held
    refine ⟨held.1.trans (Quiet.grow g id start count perm kind), ?_⟩
    unfold StackGrowth.grow
    split <;> exact held.2
  · intro ctx last v held run
    obtain ⟨quiet,sockets⟩ := held
    have lookup (x : Tid) : ctx.kernel.task? x = s.external.task? x := by simp only [KernelData.task?,quiet.tasks]
    apply execute lead ⟨m.trans (.tables quiet.tasks quiet.processes), facts.waits.of_tasks quiet.tasks⟩
      ((Handled.of_quiet quiet).ready ready) sockets (quiet.current.trans current) ((lookup t).trans found) phase child leader
      _ rfl run
    intro other t' got same
    rcases alone other t' ((lookup other).symm.trans got) with mine | isInit
    · exact mine
    · subst isInit
      obtain rfl := Option.some.inj (initFound.symm.trans ((lookup _).symm.trans got))
      exact (apart same).elim

end ProvableZdr.Gate.Proof.KfSigkill
