import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Machine.ProcessExitMemory
import ProvableZdr.Gate.Proof.Machine.ChildResume

/-!
# The task frame of a reply to `execve`

`exec_reply_frame` is the statement of `Sub.ChildExec.ReplyFrames.ExecReplyFrame`, with
`ExeTasks` spelled out as `ExeKept`: a reply to the gate child's `execve` creates no task other
than the caller's, and one that does not start the new image keeps every executable and every
task's address space.

The caller is the lone forked gate copy, the leader and only thread of its group, so the commit
re-keys nothing. Before the commit `Execve.execute` only reads, apart from one rseq flag on the
caller. A commit that fails takes the caller's cleanup (stores to user memory) and then
`Exit.fatal`, which only queues the group's exit while PID 1 lives: the old address space is
released on the install path alone.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Execs

/-- Every address space keeps its executable, and each task present after was present before
with the same address space (`Sub.ChildExec.ReplyFrames.ExeTasks`). -/
structure ExeKept (k u : KernelData) : Prop where
  exe : ∀ id, (u.space? id).bind (·.executable) = (k.space? id).bind (·.executable)
  tasks : ∀ tid new, u.task? tid = some new → ∃ old, k.task? tid = some old ∧ new.space = old.space

namespace ExeKept

theorem refl (k : KernelData) : ExeKept k k := ⟨fun _ => rfl, fun _ t found => ⟨t, found, rfl⟩⟩

theorem trans {a b c : KernelData} (ab : ExeKept a b) (bc : ExeKept b c) : ExeKept a c := by
  refine ⟨fun id => (bc.exe id).trans (ab.exe id), fun tid new found => ?_⟩
  obtain ⟨mid, was, space2⟩ := bc.tasks tid new found
  obtain ⟨old, prior, space1⟩ := ab.tasks tid mid was
  exact ⟨old, prior, space2.trans space1⟩

theorem of_tables {k u : KernelData} (spaces : u.spaces = k.spaces) (tasks : u.tasks = k.tasks) :
    ExeKept k u :=
  ⟨fun id => by simp only [KernelData.space?, spaces],
    fun _ new found => ⟨new, by simpa only [KernelData.task?, tasks] using found, rfl⟩⟩

theorem of_quiet {k u : KernelData} (quiet : Quiet k u) : ExeKept k u :=
  ⟨quiet.exe, fun _ new found => ⟨new, by simpa only [KernelData.task?, quiet.tasks] using found, rfl⟩⟩

theorem of_kept {k u : KernelData} (kept : ChildKept k u) : ExeKept k u := by
  refine ⟨kept.exe, fun tid new found => ?_⟩
  obtain ⟨old, was, space, _⟩ := kept.replied.tasks tid new found
  exact ⟨old, was, space⟩

/-- A task replaced by one with the same address space. -/
theorem setTask {k : KernelData} {tid : Tid} {task new : Task} (found : k.task? tid = some task)
    (space : new.space = task.space) : ExeKept k (k.setTask tid new) := by
  refine ⟨fun id => rfl, fun other t got => ?_⟩
  rw [task?_setTask] at got
  split at got
  · rename_i same
    cases got
    subst same
    exact ⟨task, found, space⟩
  · exact ⟨t, got, rfl⟩

/-- Stores to user memory, with their copy-on-write repairs. -/
theorem of_stores {k u : KernelData} (edits : KernelFrame.StoreEdits k u) : ExeKept k u := by
  induction edits with
  | refl => exact .refl _
  | @page k u id n copied =>
    have quiet := Quiet.cow_page k id n
    rw [copied] at quiet
    exact .of_quiet quiet
  | backing => exact .of_tables rfl rfl
  | trans _ _ a b => exact a.trans b

end ExeKept

/-! ## The commit's first write -/

/-- The task table after the commit has re-inserted the caller. -/
theorem retask_lookup (k : KernelData) (tid : Tid) (new : Task)
    (execs : Std.TreeMap Tid PendingExec compare) (reaper : Tid) (clock : TimeState)
    (other : Tid) :
    ({ k with
      current := some tid, pendingExecs := execs, namespaceReaper := reaper
      tasks := (k.tasks.erase tid).insert tid new, time := clock } : KernelData).task? other =
      if tid = other then some new else k.task? other := by
  simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase, tid_compare_eq]
  split
  · rfl
  · rfl

theorem retask_exe (k : KernelData) (tid : Tid) (new : Task)
    (execs : Std.TreeMap Tid PendingExec compare) (reaper : Tid) (clock : TimeState) {old : Task}
    (found : k.task? tid = some old) (space : new.space = old.space) :
    ExeKept k { k with
      current := some tid, pendingExecs := execs, namespaceReaper := reaper
      tasks := (k.tasks.erase tid).insert tid new, time := clock } := by
  refine ⟨fun _ => rfl, fun other t got => ?_⟩
  rw [retask_lookup] at got
  split at got
  · rename_i same
    cases got
    subst same
    exact ⟨old, found, space⟩
  · exact ⟨t, got, rfl⟩

theorem retask_waits (k : KernelData) (tid : Tid) (new : Task)
    (execs : Std.TreeMap Tid PendingExec compare) (reaper : Tid) (clock : TimeState) {old : Task}
    (found : k.task? tid = some old) (phase : new.phase = old.phase) (waits : GateWaits k) :
    GateWaits { k with
      current := some tid, pendingExecs := execs, namespaceReaper := reaper
      tasks := (k.tasks.erase tid).insert tid new, time := clock } := by
  intro other t entry wait got blocked
  rw [retask_lookup] at got
  split at got
  · cases got
    exact waits tid old entry wait found (phase ▸ blocked)
  · exact waits other t entry wait got blocked

/-! ## A commit that does not start the image -/

/-- The caller's cleanup on a gate kernel only stores to user memory. -/
theorem cleanup_edits {ctx last : Context} {tid : Tid} {t : Task} {shared : Bool} {v : Unit}
    (ran : (Exit.cleanup tid t shared).run ctx = .ok (v, last)) (waits : GateWaits ctx.kernel) :
    KernelFrame.StoreEdits ctx.kernel last.kernel :=
  Procs.MemoryFrame.exitCleanup_edits waits ran

/-- A loader failure past the point of no return, with PID 1 in another group: the caller's
group is only queued for exit. -/
theorem fatal_exe {ctx last : Context} {file : FileId} {out : Outcome} {tid : Tid}
    {cur init : Task} (current : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some cur) (initFound : ctx.kernel.task? pid1 = some init)
    (apart : init.process ≠ cur.process)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out, last)) : ExeKept ctx.kernel last.kernel := by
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
  have step : ExeKept ctx.kernel (ctx.kernel.clearUnkillable cur.process) := by
    unfold KernelData.clearUnkillable
    split
    · exact .of_tables rfl rfl
    · exact .refl _
  have peer : (ctx.kernel.clearUnkillable cur.process).task? pid1 = some init := by
    unfold KernelData.clearUnkillable
    split <;> exact initFound
  exact step.trans (.of_kept (ChildKept.fatal_with_peer peer apart ran))

set_option maxHeartbeats 1600000 in
/-- `Execve.complete` by the leader of a group other than PID 1's: unless it starts the new
image, every executable and every task's address space is as before. -/
theorem complete_exe {ctx last : Context} {work : PendingExec} {out : Outcome} {tid : Tid}
    {task init : Task} (waits : GateWaits ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (initFound : ctx.kernel.task? pid1 = some init) (apart : init.process ≠ task.process)
    (ran : (Execve.complete work).run ctx = .ok (out, last))
    (stays : ∀ ip sp, out ≠ .executes ip sp) : ExeKept ctx.kernel last.kernel := by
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
  have edits := cleanup_edits cleaned (retask_waits (ctx.kernel.modifyProcess task.process
    fun p => { p with exitedLeader := none, signalTarget := none }) tid
    { task with threadOrder := 0 } _ _ _ found rfl (waits.of_tasks rfl))
  have at4 : ExeKept ctx.kernel c4.kernel :=
    ((ExeKept.of_tables rfl rfl : ExeKept ctx.kernel (ctx.kernel.modifyProcess task.process
        fun p => { p with exitedLeader := none, signalTarget := none })).trans
      (retask_exe _ tid { task with threadOrder := 0 } _ _ _ found rfl)).trans (.of_stores edits)
  have carry {k u : KernelData} (frame : Procs.MemoryFrame k u) :
      u.current = k.current ∧ ∀ other, u.task? other = k.task? other := by
    cases frame
    exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨current4, same4⟩ := carry (Procs.MemoryFrame.of_stores edits)
  have lookup4 (other : Tid) : c4.kernel.task? other =
      if tid = other then some { task with threadOrder := 0 } else ctx.kernel.task? other :=
    (same4 other).trans (retask_lookup (ctx.kernel.modifyProcess task.process
      fun p => { p with exitedLeader := none, signalTarget := none }) tid _ _ _ _ other)
  obtain ⟨_, c5, modded, ran⟩ := run_bind_ok ran
  obtain ⟨tid', task4, cur4, found4, kernel5⟩ := run_modifyCurrentTask modded
  obtain rfl : tid = tid' := Option.some.inj (current4.symm.trans cur4)
  obtain rfl : task4 = { task with threadOrder := 0 } := by
    rw [lookup4, ite_eq_left rfl] at found4
    exact (Option.some.inj found4).symm
  have at5 : ExeKept ctx.kernel c5.kernel := by
    rw [kernel5]
    exact at4.trans (.setTask found4 rfl)
  have current5 : c5.kernel.current = some tid := by rw [kernel5]; exact cur4
  have found5 : c5.kernel.task? tid =
      some (Rseq.clear { { task with threadOrder := 0 } with robustHead := 0, clearChildTid := 0 }) := by
    rw [kernel5, task?_setTask, ite_eq_left rfl]
  have initFound5 : c5.kernel.task? pid1 = some init := by
    rw [kernel5, task?_setTask, ite_eq_right child, lookup4, ite_eq_right child]
    exact initFound
  have apart5 : init.process ≠
      (Rseq.clear { { task with threadOrder := 0 } with robustHead := 0, clearChildTid := 0 }).process :=
    fun eq => apart eq
  cases work with
  | killed file _ =>
    dsimp only at ran
    exact at5.trans (fatal_exe current5 found5 initFound5 apart5 ran)
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed, c6, asked, ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      have died := fatal_exe (same6 ▸ current5) (same6 ▸ found5) (same6 ▸ initFound5) apart5 ran
      rw [same6] at died
      exact at5.trans died
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ran
      have ran := Transfers.run_get_bind ran
      obtain ⟨files, c7, gotTable, ran⟩ := run_bind_ok ran
      obtain ⟨eq7, tabled⟩ := Transfers.run_getFileTable gotTable
      rw [eq7] at ran
      obtain ⟨proc, c8, gotProc, ran⟩ := run_bind_ok ran
      obtain ⟨cur9, c9, gotCur, ran⟩ := run_bind_ok ran
      obtain ⟨emitted, c10, emit, tail⟩ := run_bind_ok ran
      cases tail
      exact (stays _ _ rfl).elim

/-! ## The handler -/

/-- What a run of `execve` from the kernel `k` leaves: no task other than the caller's is new,
and unless the new image starts, every executable and task address space is kept. -/
def ReplyPost (k : KernelData) (tid : Tid) (out : Outcome) (g : KernelData) : Prop :=
  (∀ other new, other ≠ tid → g.task? other = some new → ∃ old, k.task? other = some old) ∧
    ((∀ ip sp, out ≠ .executes ip sp) → ExeKept k g)

/-- After an installing commit, a task other than the caller was there before the commit. -/
theorem installed_others {k u : KernelData} {tid : Tid} {task : Task}
    (installed : Installed k u tid task) {other : Tid} {new : Task} (ne : other ≠ tid)
    (got : u.task? other = some new) : ∃ old, k.task? other = some old := by
  obtain ⟨mid, built, cur, fresh, files, table, group, departs, _, _, _, inv, tasksEq, _⟩ :=
    installed.shape
  have before : mid.task? other = some new := by
    simp only [KernelData.task?, inv.tasks, tasksEq, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert, tid_compare_eq] at got
    rw [ite_eq_right (fun eq => ne eq.symm)] at got
    simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using got
  obtain ⟨old, was, _⟩ := departs.tasks other new before
  exact ⟨old, was⟩

set_option maxHeartbeats 3200000 in
/-- `execve` by the lone gate child, from the kernel `k0` the handler starts in. -/
theorem execute_reply {k0 : KernelData} {tid : Tid} {task init : Task} {raw : RawArguments}
    (waits : GateWaits k0) (sockets : OnlyVsockSockets k0) (current : k0.current = some tid)
    (found : k0.task? tid = some task) (child : tid ≠ pid1)
    (leader : task.process.leaderTid = tid)
    (only : ∀ other t, k0.task? other = some t → other = tid ∨ other = pid1)
    (alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid)
    (initFound : k0.task? pid1 = some init) (apart : init.process ≠ task.process)
    (holds : init.holdsResources = true) (differs : init.fileTable ≠ task.fileTable) :
    Outcomes (fun g => g = k0) (ReplyPost k0 tid) (Execve.execute raw) := by
  have step1 : ExeKept k0 (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) := .setTask found rfl
  have step1L : ExeKept k0 (k0.setTask tid (LinuxLemmas.Execve.limitCleared task)) := .setTask found rfl
  have elsewhere (other : Tid) (ne : other ≠ tid) :
      (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? other = k0.task? other := by
    rw [task?_setTask, ite_eq_right (fun eq => ne eq.symm)]
  have elsewhereL (other : Tid) (ne : other ≠ tid) :
      (k0.setTask tid (LinuxLemmas.Execve.limitCleared task)).task? other = k0.task? other := by
    rw [task?_setTask, ite_eq_right (fun eq => ne eq.symm)]
  have ret0 : ∀ value g, g = k0 → ReplyPost k0 tid (.returns value) g := by
    rintro value g rfl
    exact ⟨fun other new _ got => ⟨new, got⟩, fun _ => .refl _⟩
  have ret1 : ∀ value g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) →
      ReplyPost k0 tid (.returns value) g := by
    rintro value g rfl
    exact ⟨fun other new ne got => ⟨new, elsewhere other ne ▸ got⟩, fun _ => step1⟩
  have retL (_ : task.credentials.processLimitFlag = .possible) : ∀ value g,
      g = k0.setTask tid (LinuxLemmas.Execve.limitCleared task) → ReplyPost k0 tid (.returns value) g := by
    rintro value g rfl
    exact ⟨fun other new ne got => ⟨new, elsewhereL other ne ▸ got⟩, fun _ => step1L⟩
  have currentTask0 : ∀ g, g = k0 → g.currentTask? = some task := by
    rintro g rfl
    simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → g.current = some tid := by
    rintro g rfl
    exact current
  have leaf : ∀ work, Outcomes (fun g => g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (ReplyPost k0 tid) (Execve.complete work) := by
    intro work ctx last out at1 ran
    have eq1 : ctx.kernel = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := at1
    have found1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? tid =
        some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by rw [task?_setTask, ite_eq_left rfl]
    have only1 : ∀ other t, (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? other = some t →
        other = tid ∨ other = pid1 := by
      intro other t got
      by_cases same : other = tid
      · exact .inl same
      · exact only other t (elsewhere other same ▸ got)
    have initFound1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? pid1 = some init := by
      rw [elsewhere pid1 (Ne.symm child)]
      exact initFound
    have waits1 : GateWaits (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) := by
      intro other t entry wait got blocked
      rw [task?_setTask] at got
      split at got
      · cases got
        exact waits tid task entry wait found blocked
      · exact waits other t entry wait got blocked
    refine ⟨fun other new ne got => ?_, fun stays => ?_⟩
    · rcases complete_run (ctx := ctx) (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (init := init)
          (by rw [eq1]; exact fun id sock got => sockets id sock got) (by rw [eq1]; exact current)
          (by rw [eq1]; exact found1) child leader (by rw [eq1]; exact only1)
          (by rw [eq1]; exact initFound1) apart holds differs ran with
        ⟨departs, _⟩ | ⟨installed, _⟩
      · obtain ⟨old, was, _⟩ := departs.tasks other new got
        rw [eq1, elsewhere other ne] at was
        exact ⟨old, was⟩
      · obtain ⟨old, was⟩ := installed_others installed ne got
        rw [eq1, elsewhere other ne] at was
        exact ⟨old, was⟩
    · have kept := complete_exe (ctx := ctx) (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (init := init)
        (by rw [eq1]; exact waits1) (by rw [eq1]; exact current) (by rw [eq1]; exact found1)
        child leader (by rw [eq1]; exact initFound1) apart ran stays
      rw [eq1] at kept
      exact step1.trans kept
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
  exact Outcomes.execute (T := ReplyPost k0 tid) (raw := raw) current found peersEmpty ret0 retL ret1 leaf
    start ran

/-! ## The dispatch -/

/-- The driver release after a handler keeps the outcome, and changes the kernel quietly if at
all. -/
theorem driver_shape {op : SysM Outcome} {ctx last : Context} {out : Outcome}
    (ran : (withDriverReleaseOnReturn op).run ctx = .ok (out, last)) :
    ∃ mid, op.run ctx = .ok (out, mid) ∧ (last = mid ∨ Quiet mid.kernel last.kernel) := by
  unfold withDriverReleaseOnReturn at ran
  obtain ⟨o, mid, step, tail⟩ := run_bind_ok ran
  cases o with
  | returns v =>
    obtain ⟨task, c1, got, after⟩ := run_bind_ok (a := getCurrentTask)
      (f := fun t => Driver.releaseUnheld t.space >>= fun _ => pure (Outcome.returns v)) tail
    obtain ⟨same, _⟩ := run_getCurrentTask got
    subst same
    obtain ⟨_, c2, sweep, finish⟩ := run_bind_ok (a := Driver.releaseUnheld task.space)
      (f := fun _ => pure (Outcome.returns v)) after
    cases finish
    exact ⟨_, step, .inr (Resume.Quiets.driver _ sweep)⟩
  | executes ip sp => cases tail; exact ⟨_, step, .inl rfl⟩
  | exits => cases tail; exact ⟨_, step, .inl rfl⟩
  | blocked => cases tail; exact ⟨_, step, .inl rfl⟩
  | restores c f => cases tail; exact ⟨_, step, .inl rfl⟩

/-- The statement of `Sub.ChildExec.ReplyFrames.ExecReplyFrame`: a reply to the gate child's
`execve` creates no other task, and one that does not commit the new image keeps every
executable and task space. -/
theorem exec_reply_frame {s : KernelState} {answers : List Syscalls.Answer} {t : Tid}
    {r : Syscalls.Result} (call : KernelData.PendingSyscall s.external t) (mi : MachineInv s)
    (_ : s.external.pendingSyscall? t = some call)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    (∀ tid new, tid ≠ t → r.kernel.task? tid = some new → ∃ old, s.external.task? tid = some old) ∧
      ((∀ ip sp, r.outcome ≠ .executes ip sp) → ExeKept s.external r.kernel) := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : t ≠ pid1 := by
    rintro rfl
    obtain ⟨_, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [nr] at listed
    exact absurd listed (by decide)
  obtain ⟨_, only, init, initFound, holds, differs, apart⟩ := KernelFrame.childApart mi found child
  obtain ⟨index, facts⟩ := mi.procs
  have leader : call.task.process.leaderTid = t := by
    rw [facts.leaders t call.task found]
    rfl
  rw [nr] at ran
  unfold Syscalls.execute at ran
  have which : catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) := rfl
  rw [which] at ran
  obtain ⟨last, run, eq⟩ := runOutcome_ok ran
  rw [eq]
  obtain ⟨mid, body, tail⟩ := driver_shape run
  have post : ReplyPost s.external t r.outcome mid.kernel :=
    Walk.retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
      (Q := fun out g => ReplyPost s.external t out g)
      (fun g id start count permissions kind held =>
        ⟨held.1.trans (Quiet.grow g id start count permissions kind), fun sid sock got =>
          held.2 sid sock (KernelFrame.grow_socket g id start count permissions kind sid ▸ got)⟩)
      (fun {ctx l v} held stage => by
        obtain ⟨quiet, sockets⟩ := held
        have lookup : ∀ x, ctx.kernel.task? x = s.external.task? x := fun x => by
          simp only [KernelData.task?, quiet.tasks]
        have alone : ∀ other t', ctx.kernel.task? other = some t' →
            t'.process = call.task.process → other = t := by
          intro other t' got same
          rcases only other t' ((lookup other).symm.trans got) with mine | isInit
          · exact mine
          · subst isInit
            obtain rfl : init = t' :=
              Option.some.inj (initFound.symm.trans ((lookup _).symm.trans got))
            exact (apart same).elim
        have inner : ReplyPost ctx.kernel t v l.kernel :=
          execute_reply (init := init) (facts.waits.of_tasks quiet.tasks) sockets
            (quiet.current.trans current) ((lookup t).trans found) child leader
            (fun other t' got => only other t' ((lookup other).symm.trans got)) alone
            ((lookup _).trans initFound) apart holds differs rfl stage
        refine ⟨fun other new ne got => ?_, fun stays => (ExeKept.of_quiet quiet).trans (inner.2 stays)⟩
        obtain ⟨old, was⟩ := inner.1 other new ne got
        exact ⟨old, (lookup other).symm.trans was⟩)
      ⟨.refl _, mi.sockets⟩ body
  rcases tail with rfl | quiet
  · exact post
  · refine ⟨fun other new ne got => post.1 other new ne ?_, fun stays =>
      (post.2 stays).trans (.of_quiet quiet)⟩
    simpa only [KernelData.task?, quiet.tasks] using got

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
