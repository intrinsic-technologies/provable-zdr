import ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuietBase
import ProvableZdr.Gate.Proof.Sub.KfChild.QuietResume
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseRetryTrace
import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk
import ProvableZdr.Gate.Proof.Sub.KfSigkill.GateLive

/-! # `GateCalm` across a resume

A resume delivers no signal. Its retry is walked by `CalmWalk.preserve` for `GateResume s`: the gate
rows of the source are calm and all tasks other than PID 1 share one thread group. The primitives
keep it as in `KfChild.engineQuiet_resume` (the private helpers there are COPIED below with the row
set `GateAt s`; they use only that a row is not PID 1's).

A gate row of the target was a gate row of the source, or is exiting: a resume keeps every executable
(`Resume.Resumed.exe`), and it drops the selected task `q` only when the retry exits and `q` then has
exit work (`Resume.restoredSelection`, `resume_selection`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof.Sub.KfChild

/-! ## The selection after a resume -/

private instance trueProperty : RetryWalk.Property (fun _ : KernelData => True) where
  tables := by intros; trivial
  task := by intros; trivial
  stores := by intros; trivial
  queue := by intros; trivial
  fatal := by intros; trivial
  reap := by intros; trivial
  grow := by intros; trivial

/-- After a resume, the old selection `q` is kept, unless `q` is gone or has exit work. -/
private def SelectionKept (q : Tid) (k : KernelData) : Prop :=
  k.current = some q ∨ (k.task? q).any (·.exitWork.isNone) = false

private theorem SelectionKept.quiet {q : Tid} {k u : KernelData} (quiet : Quiet k u)
    (old : SelectionKept q k) : SelectionKept q u := by
  have lookup : u.task? q = k.task? q := by simp only [KernelData.task?, quiet.tasks]
  unfold SelectionKept
  rw [quiet.current, lookup]
  exact old

/-- The trace part of `TaskPhases.resume` (Sub/KfFields/TaskPhaseResume.lean, `traced`), adapted:
the retry body keeps the socket families (`RetryWalk.chosen` with the trivial property), so the
release is quiet (`Resume.releaseMany`), and the restored selection is the old one or nothing. -/
private theorem selection_traced {g m tid t e w} (trace : TaskPhases.Retry.Trace g m tid t e w)
    (gate : GateWait w) (row : g.task? tid = some t) (ready : Files.DeliveryReady g)
    (free : VM.NoKvm g) (sockets : OnlyVsockSockets g) (q : Tid) (cur : g.current = some q) :
    SelectionKept q m := by
  cases trace with
  | inPlace eq _ _ _ =>
    have ops := (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume
      ProvableZdr.Gate.Proof.Resume.operationsReady) ready tid t e gate
    rcases ops.2 with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases eq.symm.trans h
  | @selected op c mid out after final v events pick start ran batch rec dead released =>
    cases batch
    have seed : RetryWalk.State (fun _ : KernelData => True) (Resume.started g tid t e) := by
      unfold Resume.started
      exact ⟨trivial, KfSigkill.ready_setTask (k := {g with current := some tid})
        (KfSigkill.ready_current ready _) row rfl, ⟨free.files, free.vms⟩, sockets⟩
    have initial : RetryWalk.State (fun _ : KernelData => True) c.kernel := start ▸ seed
    have acted := RetryWalk.chosen gate pick initial ran
    have protocols : OnlyVsockSockets v := by cases rec <;> exact acted.2.2.2
    let last := {v with current := Resume.restoredSelection g v out}
    have sockets' : OnlyVsockSockets last := protocols
    apply SelectionKept.quiet (Resume.releaseMany (k := last) (.inl sockets') released)
    unfold SelectionKept
    change Resume.restoredSelection g v out = some q ∨ (v.task? q).any (·.exitWork.isNone) = false
    unfold Resume.restoredSelection
    rw [cur]
    split
    · cases keep : (v.task? q).any (·.exitWork.isNone)
      · exact .inr rfl
      · exact .inl (by simp [Option.filter, keep])
    · exact .inl rfl

/-- A resume keeps the selected task `q`, unless `q` is gone or has exit work. -/
theorem resume_selection {s u : KernelState} {tid answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) (q : Tid)
    (cur : s.external.current = some q) :
    u.external.current = some q ∨ (u.external.task? q).any (·.exitWork.isNone) = false := by
  obtain ⟨t, e, w, g, m, row, phase, grow, trace, sweep⟩ := TaskPhases.Retry.edge step
  obtain ⟨_, facts⟩ := mi.procs
  have growth := grow.quiet
  have aux : Files.DeliveryReady g ∧ VM.NoKvm g ∧ OnlyVsockSockets g := by
    apply grow.induct_state ⟨Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions,
      mi.pid1.noKvm, mi.sockets⟩
    intro v sid a n region _ held
    unfold StackGrowth.grow
    split <;> exact ⟨⟨held.1.root, held.1.init, held.1.actions⟩,
      ⟨held.2.1.files, held.2.1.vms⟩, held.2.2⟩
  have hit : g.task? tid = some t := by simpa only [KernelData.task?, growth.tasks] using row
  have after_ := selection_traced trace (facts.waits tid t e w row phase) hit aux.1 aux.2.1 aux.2.2 q
    (growth.current.trans cur)
  change SelectionKept q u.external
  generalize bound : u.external = last at sweep ⊢
  cases sweep with
  | skip => exact after_
  | ran same action => exact (same ▸ after_).quiet (Resume.Quiets.driver _ action)

/-! ## The walk -/

/-- What a resume keeps: calm rows of a set `E` of tasks other than PID 1, and one group besides
PID 1's. -/
def RowsResume (E : Tid → Prop) (k : KernelData) : Prop :=
  CalmRows E k ∧ LoneGroup k ∧ ∀ q, E q → q ≠ pid1

/-- What a resume keeps: calm gate rows of `s`, and one group besides PID 1's. -/
abbrev GateResume (s : KernelState) : KernelData → Prop := RowsResume (GateAt s)

/-- Copy of `same_rows` (Sub/KfChild/QuietResume.lean). -/
private theorem same_rows {k u : KernelData} (tasks : u.tasks = k.tasks) :
    ∀ id t, u.task? id = some t → ∃ b, k.task? id = some b ∧ b.process = t.process :=
  fun _ t row => ⟨t, by simpa only [KernelData.task?, tasks] using row, rfl⟩

/-- Copy of `calm_setTask` (Sub/KfChild/QuietResume.lean). -/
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

/-- Copy of `calm_queue` (Sub/KfChild/QuietResume.lean). -/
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

/-- Copy of `queue_rows` (Sub/KfChild/QuietResume.lean). -/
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

/-- Copy of `fatal_calm` (Sub/KfChild/QuietResume.lean), for `RowsResume`. -/
private theorem fatal_calm {E : Tid → Prop} {k : KernelData} {pid : ProcessId} {proc : Process}
    (status : ExitStatus) (old : RowsResume E k) (group : k.process? pid = some proc)
    (notInit : pid ≠ .namespaceInit) (initRow : (k.task? pid1).map Task.process = some .namespaceInit)
    (caller : ∃ id t, k.task? id = some t ∧ t.process = pid) :
    RowsResume E (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)) := by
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
  refine ⟨fun id mem => ?_, old.2.1.of_rows rows, old.2.2⟩
  intro t' p' row grp _ lv _
  obtain ⟨b, hb, pb⟩ := rows id t' row
  have inGroup : t'.process = pid := by
    rw [← pb, old.2.1 id b cid ct hb (old.2.2 id mem) crow callerChild, cproc]
  rw [inGroup] at grp
  rw [grp] at commit
  simp [lv] at commit

/-- Copy of `reap_calm` (Sub/KfChild/QuietResume.lean), for `RowsResume`. -/
private theorem reap_calm {E : Tid → Prop} {k : KernelData} (pid parent : ProcessId) (total : ResourceUsage)
    (old : RowsResume E k) :
    RowsResume E ((k.reapProcess pid).modifyProcess parent fun p => {p with reapedUsage := p.reapedUsage.add total}) := by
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
  exact ⟨fun id mem => (old.1 id mem).of_views (tasks id) groups, old.2.1.of_rows rows, old.2.2⟩

/-- Copy of `resumeCalm_property` (Sub/KfChild/QuietResume.lean), for `RowsResume`. -/
instance rowsResume_property (E : Tid → Prop) : CalmWalk.Property (RowsResume E) where
  tables := by
    intro k u h tasks _ _ _ _ procs
    exact ⟨h.1.setter (SetterFrame.of_tables tasks procs), h.2.1.of_rows (same_rows tasks), h.2.2⟩
  task := by
    intro k i t a h row _ _ process pending wake mask active
    refine ⟨calm_setTask h.1 row process pending wake mask active, h.2.1.of_rows ?_, h.2.2⟩
    intro id t' row'
    rw [task?_setTask] at row'
    split at row'
    · subst i; cases row'; exact ⟨t, row, process.symm⟩
    · exact ⟨t', row', rfl⟩
  stores := by
    intro k u h edits
    have fr := Procs.MemoryFrame.of_stores edits
    cases fr
    exact ⟨h.1.setter (SetterFrame.of_tables rfl rfl), h.2.1.of_rows (same_rows rfl), h.2.2⟩
  queue := by
    intro k id info h blocked
    exact ⟨calm_queue id info h.1 blocked, h.2.1.of_rows (queue_rows id info), h.2.2⟩
  fatal := by
    intro k pid proc status h group notInit initRow caller
    exact fatal_calm status h group notInit initRow caller
  reap := by
    intro k pid parent total h
    exact reap_calm pid parent total h
  grow := by
    intro k id a n m _ h
    unfold StackGrowth.grow
    split <;> exact ⟨h.1.setter (SetterFrame.of_tables rfl rfl), h.2.1.of_rows (same_rows rfl), h.2.2⟩

/-- The walk instance for `GateResume`. -/
instance gateResume_property (s : KernelState) : CalmWalk.Property (GateResume s) :=
  rowsResume_property (GateAt s)

/-- `GateCalm` across a resume. -/
theorem gateCalm_resume {h s w u es tid answers} (_inv : Invariant installed h s w)
    (src : SourceFacts h s) (old : GateCalm s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : GateCalm u := by
  have mi := src.machine
  have lone : LoneGroup s.external := by
    intro a ta b tb ra na rb nb
    obtain ⟨_, alone, _⟩ := KernelFrame.childApart mi ra na
    rcases alone b tb rb with same | init
    · subst same; rw [ra] at rb; cases rb; rfl
    · exact absurd init nb
  have done_ := CalmWalk.preserve (F := GateResume s) mi ⟨old, lone, fun _ g => g.1⟩ step
  have frame := KernelFrame.resume mi step
  obtain ⟨_, _, task, _, _, _, _, before, _, history, _, _⟩ := frame.trace
  intro id gate
  obtain ⟨child, engine, other⟩ := gate
  cases row : u.external.task? id with
  | none => intro t p found; rw [row] at found; cases found
  | some new =>
    have image : childExecutable u id = childExecutable s id := by
      by_cases self : id = tid
      · subst self
        obtain ⟨space, _⟩ := history.self new row
        exact childExecutable_of_task history.exe row before space
      · obtain ⟨prev, was, kept⟩ := history.others id new self row
        exact childExecutable_of_task history.exe row was kept.1
    by_cases cur : s.external.current = some id
    · rcases resume_selection mi step id cur with sel | dead
      · exact (other sel).elim
      · intro t p found _ active _ _
        rw [row] at found
        cases found
        rw [row] at dead
        simp [active] at dead
    · exact done_.1 id ⟨child, fun e => engine (image.trans e), cur⟩

end ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuiet
