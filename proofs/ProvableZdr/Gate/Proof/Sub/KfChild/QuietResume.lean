import ProvableZdr.Gate.Proof.Sub.KfChild.Calm
import ProvableZdr.Gate.Proof.Sub.KfChild.CalmWalk
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers

/-! # (c) The engine stays quiet across a resume

A resume delivers no signal. The retry it runs is walked by `CalmWalk.preserve` for the
predicate `ResumeCalm s`: the engine rows of the source are calm, and all tasks other than PID 1
share one thread group. The walk's primitives keep it:
- a task update keeps the row's queues, wake flag and mask, and is active only if the row was;
- a queued `SIGPIPE` is blocked (`CalmWalk.prepare_queued_blocked`);
- a group exit is the exit of the caller's group, which is not init's, so by the lone group it is
  the group of every engine row, and each of those rows is in an exiting group;
- a reap removes rows and groups, and changes no surviving signal view (`reap_task_signalView`).
An engine row of the target was an engine row of the source: a resume keeps every executable
and every task's address space (`Resume.Resumed`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- All tasks other than PID 1 belong to one thread group. -/
def LoneGroup (k : KernelData) : Prop :=
  ∀ a ta b tb, k.task? a = some ta → a ≠ pid1 → k.task? b = some tb → b ≠ pid1 → ta.process = tb.process

/-- What a resume keeps: calm engine rows of `s`, and one group besides PID 1's. -/
def ResumeCalm (s : KernelState) (k : KernelData) : Prop :=
  CalmRows (EngineAt s) k ∧ LoneGroup k

theorem LoneGroup.of_rows {k u : KernelData} (old : LoneGroup k)
    (rows : ∀ id t, u.task? id = some t → ∃ b, k.task? id = some b ∧ b.process = t.process) :
    LoneGroup u := by
  intro a ta b tb ra na rb nb
  obtain ⟨a', ha, pa⟩ := rows a ta ra
  obtain ⟨b', hb, pb⟩ := rows b tb rb
  rw [← pa, ← pb]
  exact old a a' b b' ha na hb nb

/-- A row whose task view is unchanged, in a kernel whose surviving groups keep their views,
stays calm. -/
theorem CalmRow.of_views {k u : KernelData} {id : Tid} (old : CalmRow k id)
    (task : (u.task? id).map taskSignalView = (k.task? id).map taskSignalView)
    (groups : ∀ q p, u.process? q = some p →
      ∃ g, k.process? q = some g ∧ processSignalView g = processSignalView p) :
    CalmRow u id := by
  intro t p row group active live clean
  rw [row, Option.map_some] at task
  obtain ⟨b, before, eq⟩ := Option.map_eq_some_iff.mp task.symm
  obtain ⟨process, work, pending, wake, mask⟩ :
      b.process = t.process ∧ b.exitWork = t.exitWork ∧ b.pendingSignals = t.pendingSignals ∧
      b.sharedSignalWake = t.sharedSignalWake ∧ b.blockedSignals = t.blockedSignals := by
    simpa only [taskSignalView, Prod.mk.injEq] using eq
  obtain ⟨g, prior, geq⟩ := groups _ _ group
  obtain ⟨shared, exiting, _⟩ :
      g.sharedPending = p.sharedPending ∧ g.groupExit = p.groupExit ∧ _ := by
    simpa only [processSignalView, Prod.mk.injEq] using geq
  have calm := old b g before (process ▸ prior) (work.trans active) (exiting.trans live)
    (by simpa only [pending, shared] using clean)
  simpa only [Task.signalPending, Task.unblockedSignals, wake, pending, mask] using calm

private theorem same_rows {k u : KernelData} (tasks : u.tasks = k.tasks) :
    ∀ id t, u.task? id = some t → ∃ b, k.task? id = some b ∧ b.process = t.process :=
  fun _ t row => ⟨t, by simpa only [KernelData.task?, tasks] using row, rfl⟩

private theorem calm_setTask {E : Tid → Prop} {k : KernelData} {i : Tid} {t a : Task}
    (old : CalmRows E k) (row : k.task? i = some t) (process : a.process = t.process)
    (pending : a.pendingSignals = t.pendingSignals) (wake : a.sharedSignalWake = t.sharedSignalWake)
    (mask : a.blockedSignals = t.blockedSignals) (active : a.exitWork = none → t.exitWork = none) :
    CalmRows E (k.setTask i a) := by
  intro id mem
  by_cases same : i = id
  · subst same
    intro t' p' row' group act lv clean
    rw [task?_setTask, ite_eq_left_of_eq_true _ _ (eq_self i)] at row'
    cases row'
    have g' : k.process? t.process = some p' := by rw [← process]; exact group
    have calm := old i mem t p' row g' (active act) lv
      (fun info m => clean info (by rw [pending]; exact m))
    simpa only [Task.signalPending, Task.unblockedSignals, pending, wake, mask] using calm
  · exact (old id mem).of_views (by rw [task?_setTask, ite_eq_right_of_eq_false _ _ (eq_false same)]) (fun q p got => ⟨p, got, rfl⟩)

private theorem calm_queue {E : Tid → Prop} {k : KernelData} (id : Tid) (info : Signal.Info)
    (old : CalmRows E k)
    (blocked : ∀ t, k.task? id = some t → Signal.member t.blockedSignals info.number = true) :
    CalmRows E (k.modifyTask id fun t => {t with pendingSignals := t.pendingSignals ++ [info]}) := by
  intro q mem
  by_cases same : id = q
  · subst same
    intro t' p' row group act lv clean
    rw [task?_modifyTask, ite_eq_left_of_eq_true _ _ (eq_self id)] at row
    obtain ⟨t, hit, rfl⟩ := Option.map_eq_some_iff.mp row
    have calm := old id mem t p' hit group act lv
      (fun i m => clean i (m.imp (fun x => List.mem_append_left _ x) (fun x => x)))
    have b := blocked t hit
    simp only [Task.signalPending, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at calm ⊢
    refine ⟨calm.1, ?_⟩
    simp only [Task.unblockedSignals, List.filter_append, List.filter_cons, b, Bool.not_true,
      Bool.false_eq_true, ite_false, List.filter_nil, List.append_nil]
    exact calm.2
  · exact (old q mem).of_views (by rw [task?_modifyTask, ite_eq_right_of_eq_false _ _ (eq_false same)]) (fun q p got => ⟨p, got, rfl⟩)

private theorem queue_rows {k : KernelData} (id : Tid) (info : Signal.Info) :
    ∀ q t, (k.modifyTask id fun t => {t with pendingSignals := t.pendingSignals ++ [info]}).task? q = some t →
      ∃ b, k.task? q = some b ∧ b.process = t.process := by
  intro q t row
  rw [task?_modifyTask] at row
  split at row
  · subst id
    obtain ⟨b, hit, rfl⟩ := Option.map_eq_some_iff.mp row
    exact ⟨b, hit, rfl⟩
  · exact ⟨t, row, rfl⟩

private theorem fatal_calm {s : KernelState} {k : KernelData} {pid : ProcessId} {proc : Process}
    (status : ExitStatus) (old : ResumeCalm s k) (group : k.process? pid = some proc)
    (notInit : pid ≠ .namespaceInit) (initRow : (k.task? pid1).map Task.process = some .namespaceInit)
    (caller : ∃ id t, k.task? id = some t ∧ t.process = pid) :
    ResumeCalm s (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)) := by
  obtain ⟨cid, ct, crow, cproc⟩ := caller
  have kept := ScheduleRows.group_exit k pid proc status (k.threadsInOrder pid)
  have commit := startGroupExit_commits k group status (k.threadsInOrder pid)
  have rows : ∀ id t, (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)).task? id = some t →
      ∃ b, k.task? id = some b ∧ b.process = t.process := by
    intro id t row
    have same := kept.tasks id
    rw [row, Option.map_some] at same
    obtain ⟨b, hb, eq⟩ := Option.map_eq_some_iff.mp same.symm
    exact ⟨b, hb, congrArg (fun x => x.1) eq⟩
  have callerChild : cid ≠ pid1 := by
    rintro rfl
    rw [crow, Option.map_some] at initRow
    exact notInit (cproc.symm.trans (Option.some.inj initRow))
  refine ⟨fun id mem => ?_, old.2.of_rows rows⟩
  intro t' p' row grp _ lv _
  obtain ⟨b, hb, pb⟩ := rows id t' row
  have inGroup : t'.process = pid := by
    rw [← pb, old.2 id b cid ct hb mem.1 crow callerChild, cproc]
  rw [inGroup] at grp
  rw [grp] at commit
  simp [lv] at commit

private theorem reap_calm {s : KernelState} {k : KernelData} (pid parent : ProcessId) (total : ResourceUsage)
    (old : ResumeCalm s k) :
    ResumeCalm s ((k.reapProcess pid).modifyProcess parent fun p => {p with reapedUsage := p.reapedUsage.add total}) := by
  have tasks (q : Tid) : (((k.reapProcess pid).modifyProcess parent
      fun p => {p with reapedUsage := p.reapedUsage.add total}).task? q).map taskSignalView =
      (k.task? q).map taskSignalView := reap_task_signalView k pid q
  have erased (x : ProcessId) (p : Process) (got : (k.reapProcess pid).process? x = some p) :
      k.process? x = some p := by
    change (k.processes.erase pid)[x]? = some p at got
    rw [Std.TreeMap.getElem?_erase] at got
    split at got
    · contradiction
    · exact got
  have groups : ∀ q p, ((k.reapProcess pid).modifyProcess parent
      fun p => {p with reapedUsage := p.reapedUsage.add total}).process? q = some p →
      ∃ g, k.process? q = some g ∧ processSignalView g = processSignalView p := by
    intro q p got
    rw [Procs.process?_modifyProcess] at got
    split at got
    · rename_i same
      subst same
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp got
      exact ⟨g, erased _ _ hg, rfl⟩
    · exact ⟨p, erased _ _ got, rfl⟩
  have rows : ∀ id t, ((k.reapProcess pid).modifyProcess parent
      fun p => {p with reapedUsage := p.reapedUsage.add total}).task? id = some t →
      ∃ b, k.task? id = some b ∧ b.process = t.process := by
    intro id t row
    have same := tasks id
    rw [row, Option.map_some] at same
    obtain ⟨b, hb, eq⟩ := Option.map_eq_some_iff.mp same.symm
    exact ⟨b, hb, congrArg (fun x => x.1) eq⟩
  exact ⟨fun id mem => (old.1 id mem).of_views (tasks id) groups, old.2.of_rows rows⟩

instance resumeCalm_property (s : KernelState) : CalmWalk.Property (ResumeCalm s) where
  tables := by
    intro k u h tasks _ _ _ _ procs
    exact ⟨h.1.setter (SetterFrame.of_tables tasks procs), h.2.of_rows (same_rows tasks)⟩
  task := by
    intro k i t a h row _ _ process pending wake mask active
    refine ⟨calm_setTask h.1 row process pending wake mask active, h.2.of_rows ?_⟩
    intro id t' row'
    rw [task?_setTask] at row'
    split at row'
    · subst i; cases row'; exact ⟨t, row, process.symm⟩
    · exact ⟨t', row', rfl⟩
  stores := by
    intro k u h edits
    have fr := Procs.MemoryFrame.of_stores edits
    cases fr
    exact ⟨h.1.setter (SetterFrame.of_tables rfl rfl), h.2.of_rows (same_rows rfl)⟩
  queue := by
    intro k id info h blocked
    exact ⟨calm_queue id info h.1 blocked, h.2.of_rows (queue_rows id info)⟩
  fatal := by
    intro k pid proc status h group notInit initRow caller
    exact fatal_calm status h group notInit initRow caller
  reap := by
    intro k pid parent total h
    exact reap_calm pid parent total h
  grow := by
    intro k id a n m _ h
    unfold StackGrowth.grow
    split <;> exact ⟨h.1.setter (SetterFrame.of_tables rfl rfl), h.2.of_rows (same_rows rfl)⟩

/-- (c) The engine stays quiet across a resume. -/
theorem engineQuiet_resume {h s w u es tid answers} (_inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es) :
    EngineQuiet u := by
  have lone : LoneGroup s.external := by
    intro a ta b tb ra na rb nb
    obtain ⟨_, alone, _⟩ := KernelFrame.childApart mi ra na
    rcases alone b tb rb with same | init
    · subst same; rw [ra] at rb; cases rb; rfl
    · exact absurd init nb
  have done_ := CalmWalk.preserve (F := ResumeCalm s) mi ⟨CalmRows.of_quiet mi.childCalls.quiet, lone⟩ step
  have frame := KernelFrame.resume mi step
  obtain ⟨_, _, task, _, _, _, _, before, _, history, _, _⟩ := frame.trace
  apply quiet_of_calm
  intro id ⟨child, engine⟩
  refine done_.1 id ⟨child, ?_⟩
  cases row : u.external.task? id with
  | none => simp [childExecutable, row] at engine
  | some new =>
    by_cases self : id = tid
    · subst self
      obtain ⟨space, _⟩ := history.self new row
      rw [← childExecutable_of_task history.exe row before space]
      exact engine
    · obtain ⟨prev, was, kept⟩ := history.others id new self row
      rw [← childExecutable_of_task history.exe row was kept.1]
      exact engine

end ProvableZdr.Gate.Proof.Sub.KfChild
