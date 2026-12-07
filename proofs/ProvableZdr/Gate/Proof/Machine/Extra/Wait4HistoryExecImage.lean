import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryMemory
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryRun
import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectExit
import ProvableZdr.Gate.Proof.Machine.Fields.MasksDeparted
import ProvableZdr.Gate.Proof.Machine.ChildExecve

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler.ExecImage
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk Execs
variable {base : KernelData}

/-- The parent retains its phase and dispositions, and each connect holder in
the new kernel already held that same open description. -/
abbrev Frame (base k : KernelData) := Rows base k ∧ VsockConnect.Kept base k

private theorem holder_insert {k u : KernelData} {tid : Tid} {t : Task} (none : t.heldWait = Option.none)
    (edit : ∀ id, u.task? id = if tid = id then some t else k.task? id) : VsockConnect.Kept k u := by
  rintro id file ⟨v,row,held⟩
  rw [edit] at row
  split at row
  · cases row; rw [none] at held; cases held
  · exact ⟨v,row,held⟩

theorem set_other {k : KernelData} {tid : Tid} (old : Frame base k) (peer : tid ≠ pid1)
    (t : Task) (none : t.heldWait = Option.none) : Frame base (k.setTask tid t) := by
  refine ⟨⟨fun off => ?_,old.1.disposition⟩,old.2.trans (holder_insert none (fun id => by rw [task?_setTask]))⟩
  rw [task?_setTask,ite_eq_right peer]; exact old.1.phase off

private theorem before_cleanup {k u : KernelData} {tid : Tid} {task : Task} {entry}
    (h : Frame base k ∧ GateWaits k) (peer : tid ≠ pid1) (found : k.task? tid = some task) (phase : task.phase = .syscall entry)
    (tasks : u.tasks = (k.tasks.erase tid).insert tid {task with threadOrder := 0})
    (groups : u.processes = k.processes) :
    (Frame base u ∧ GateWaits u) ∧ u.task? tid = some {task with threadOrder := 0} := by
  have lookup (id : Tid) : u.task? id = if tid = id then some {task with threadOrder := 0} else k.task? id := by
    simp only [KernelData.task?,tasks,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
      Std.TreeMap.getElem?_erase,tid_compare_eq]
    split <;> rfl
  refine ⟨⟨⟨⟨fun off => ?_,fun sig => (h.1.1.disposition sig).of_processes groups⟩,
    h.1.2.trans (holder_insert (by change task.heldWait = none; simp [Task.heldWait,phase]) lookup)⟩, ?_⟩,by simp only [lookup,ite_true]⟩
  · rw [lookup,ite_eq_right peer]; exact h.1.1.phase off
  · intro id t e w row ph
    rw [lookup] at row
    split at row
    · subst id; cases row; change task.phase = _ at ph; rw [phase] at ph; cases ph
    · exact h.2 _ _ _ _ row ph

private theorem fatal {ctx last : Context} {file : FileId} {out : Outcome} {tid : Tid}
    {cur : Task} (m : Frame base ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some cur)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out, last)) : Frame base last.kernel := by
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

  have cleared : ScheduleRows.Kept ctx.kernel (ctx.kernel.clearUnkillable cur.process) := by
    unfold KernelData.clearUnkillable
    split
    · exact (privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.modify_group) _ _ _ (fun _ => rfl)
    · exact .refl _
  have ready' := (privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.Kept.ready) cleared ready
  obtain ⟨phase,rows⟩ := fatal_parent_rows ready' ran
  have saved : (ctx.kernel.clearUnkillable cur.process).tasks = ctx.kernel.tasks := by
    unfold KernelData.clearUnkillable; split <;> rfl
  refine ⟨⟨fun off => ?_,fun sig => ((m.1.disposition sig).schedule_rows cleared).schedule_rows rows⟩,
    (m.2.trans (VsockConnect.Kept.tables saved)).trans (VsockConnect.Kept.fatal_handler ready' ran)⟩
  simpa only [KernelData.task?, saved] using phase.1.trans (by simpa only [KernelData.task?,saved] using m.1.phase off)

private theorem group_read {c l : Context} {p : Process} (ran : getProcess.run c = .ok (p,l)) :
    c.kernel.currentProcess? = some p := by
  unfold getProcess at ran
  have ran := Transfers.run_get_bind ran
  split at ran
  · cases ran; assumption
  · contradiction

set_option maxHeartbeats 3200000 in
theorem complete {ctx last : Context} {work : PendingExec} {out : Outcome} {tid : Tid} {task : Task} {entry}
    (h : Frame base ctx.kernel ∧ GateWaits ctx.kernel) (ready : Files.DeliveryReady ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (phase : task.phase = .syscall entry) (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) : Frame base last.kernel := by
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
  have mk : Frame base k := ⟨h.1.1.group _ _ (fun _ => rfl),h.1.2⟩
  have start {c : Context} (tasks : c.kernel.tasks = (k.tasks.erase tid).insert tid {task with threadOrder := 0})
      (groups : c.kernel.processes = k.processes) (selected : c.kernel.current = some tid)
      (run : (Exit.cleanup tid task (Exit.mmShared c.kernel tid task)).run c = .ok ((),c4)) :
      Frame base c4.kernel ∧ c4.kernel.current = some tid ∧ c4.kernel.task? tid = some {task with threadOrder := 0} := by
    obtain ⟨rows,atTid⟩ := before_cleanup ⟨mk,h.2⟩ child (show k.task? tid = some task from found) phase tasks groups
    have frame := Procs.MemoryFrame.exitCleanup rows.2 run
    have eqs {v : KernelData} (frame : Procs.MemoryFrame c.kernel v) :
        v.current = some tid ∧ v.task? tid = some {task with threadOrder := 0} := by cases frame; exact ⟨selected,atTid⟩
    have tasks_kept {k u : KernelData} (m : Procs.MemoryFrame k u) : u.tasks = k.tasks := by cases m; rfl
    exact ⟨⟨rows.1.1.memory frame,rows.1.2.trans (.tables (tasks_kept frame))⟩,eqs frame⟩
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
  have m5 : Frame base c5.kernel := by
    rw [kernel5]
    exact set_other m4 child _ (by change task.heldWait = none; simp [Task.heldWait,phase])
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
  | killed file _ => exact fatal m5 ready5 current5 found5 ran
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed, c6, asked, ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact fatal (same6 ▸ m5) (same6 ▸ ready5) (same6 ▸ current5) (same6 ▸ found5) ran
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
      have post {b : KernelData} {es} {new : Task} {group : Process}
          (tasks : b.tasks = c6.kernel.tasks.insert tid' new)
          (groups : b.processes = c6.kernel.processes.insert task.process group)
          (none : new.heldWait = Option.none) (socks : OnlyVsockSockets b)
          (run : b.releaseDepartedE [task] = .ok (uc10,es)) : Frame base uc10 := by
        have initGroup : task.process ≠ .namespaceInit := fun same => child (leader.symm.trans (congrArg ProcessId.leaderTid same))
        have parentTask : b.task? pid1 = c6.kernel.task? pid1 := by
          simp [KernelData.task?,tasks,Std.TreeMap.getElem?_insert,child]
        have parentProcess : b.process? .namespaceInit = c6.kernel.process? .namespaceInit := by
          simp only [KernelData.process?,groups,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert]
          split
          · exact (initGroup (Std.LawfulEqOrd.eq_of_compare (by assumption))).elim
          · rfl
        have prior : Frame base c6.kernel := same6 ▸ m5
        have built : Rows base b := ⟨fun off => (congrArg (Option.map Task.phase) parentTask).trans (prior.1.phase off),
          fun sig p row => prior.1.disposition sig p (parentProcess ▸ row)⟩
        obtain ⟨ts,gs⟩ := MaskSteps.releaseDeparted socks run
        have carry := holder_insert (k := c6.kernel) (u := b) (tid := tid') none (fun id => by
          simp only [KernelData.task?,tasks,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,tid_compare_eq])
        exact ⟨built.tables ts gs, (prior.2.trans carry).trans (.tables ts)⟩
      apply post (run := released)
      · rfl
      · rfl
      · rfl
      · exact fun id sock hit => socks6 id sock hit

end ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler.ExecImage
