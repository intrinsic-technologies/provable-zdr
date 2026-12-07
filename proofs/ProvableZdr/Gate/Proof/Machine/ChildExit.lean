import ProvableZdr.Gate.Proof.Machine.ChildCoverage
import ProvableZdr.Gate.Proof.Files.ExitStages
import ProvableZdr.Gate.Proof.Files.FinishProcess
import LinuxUserProofs.VM.ExitGroup
import ProvableZdr.Gate.LinuxLemmas.Syscall
import ProvableZdr.Gate.LinuxLemmas.Futex
import ProvableZdr.Gate.LinuxLemmas.FileTable
import ProvableZdr.Gate.LinuxLemmas.Execve

/-! # Exit steps and the child fields

An exit stage releases the departing task's descriptor table and address space, which the handler
frame (`ChildReplied`) does not allow: there every address space keeps its executable. `Departs`
is the frame of the exit code. A task keeps its address space, its descriptor table and its saved
entry, an exiting task stays exiting, and a task whose address space is released is an exiting
task whose descriptor table is released too. The fields ask nothing of such a task: it has no
saved entry and no descriptor. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- One task across exit code. The last clause is the class of the task: its executable is the one
it had, or it is exiting and its descriptor table is gone. -/
def TaskDeparts (k u : KernelData) (tid : Tid) (old new : Task) : Prop :=
  new.space = old.space ∧ new.fileTable = old.fileTable ∧ new.process = old.process ∧
  (∀ entry, new.phase = .syscall entry →
    old.phase = .syscall entry ∧ (u.current = some tid → k.current = some tid)) ∧
  (∀ entry, ChildWaiting new.phase entry → ChildWaiting old.phase entry) ∧
  (old.rseq = none → new.rseq = none) ∧
  (∀ work, old.phase = .exiting work → ∃ next, new.phase = .exiting next) ∧
  ((u.space? new.space).bind (·.executable) = (k.space? old.space).bind (·.executable) ∨
    (u.fileTable? new.fileTable = none ∧ (∃ work, new.phase = .exiting work) ∧
      (u.space? new.space).bind (·.executable) = none))

/-- The frame of the exit code: no new task, descriptor or open description; PID 1's task stays,
in its group, with its descriptor table and its resources; the host facts are as they were; no
new group, and each surviving one keeps its dispositions and its parent; PID 1's saved context is
kept in coverage's sense (`Coverage.Kept`). -/
structure Departs (k u : KernelData) : Prop where
  tasks : ∀ tid new, u.task? tid = some new →
    ∃ old, k.task? tid = some old ∧ TaskDeparts k u tid old new
  init : ∀ old, k.task? pid1 = some old → ∃ new, u.task? pid1 = some new ∧
    new.process = old.process ∧ new.fileTable = old.fileTable ∧
    (old.holdsResources = true → new.holdsResources = true) ∧
    ((k.fileTable? old.fileTable).isSome = true → (u.fileTable? new.fileTable).isSome = true)
  tables : TablesKept k u
  files : FilesKept k u
  host : u.hostFacts = k.hostFacts
  groups : ∀ pid g, u.process? pid = some g → ∃ g0, k.process? pid = some g0 ∧
    g.signalActions = g0.signalActions ∧ g.parentThread = g0.parentThread
  kept : Coverage.Kept k u
  taskRows : HandlerTasks k u

namespace Departs

theorem refl (k : KernelData) : Departs k k :=
  ⟨fun _ task found => ⟨task, found, rfl, rfl, rfl, fun _ pending => ⟨pending, id⟩,
    fun _ waits => waits, id, fun work exiting => ⟨work, exiting⟩, .inl rfl⟩,
    fun old found => ⟨old, found, rfl, rfl, id, id⟩, .refl k, .refl k, rfl,
    fun _ g got => ⟨g, got, rfl, rfl⟩, .refl k, .same rfl⟩

theorem trans {a b c : KernelData} (ab : Departs a b) (bc : Departs b c) : Departs a c := by
  refine ⟨?_, ?_, ab.tables.trans bc.tables, ab.files.trans bc.files,
    bc.host.trans ab.host, ?_, ab.kept.trans bc.kept, ab.taskRows.trans bc.taskRows⟩
  rotate_left
  · intro old found
    obtain ⟨mid, was, group1, table1, holds1, tabled1⟩ := ab.init old found
    obtain ⟨new, got, group2, table2, holds2, tabled2⟩ := bc.init mid was
    exact ⟨new, got, group2.trans group1, table2.trans table1, fun held => holds2 (holds1 held),
      fun present => tabled2 (tabled1 present)⟩
  · intro pid g got
    obtain ⟨g1, was1, actions1, parent1⟩ := bc.groups pid g got
    obtain ⟨g0, was0, actions0, parent0⟩ := ab.groups pid g1 was1
    exact ⟨g0, was0, actions1.trans actions0, parent1.trans parent0⟩
  intro tid new found
  obtain ⟨mid, was, space2, table2, group2, calls2, waits2, rseq2, exits2, class2⟩ :=
    bc.tasks tid new found
  obtain ⟨old, origin, space1, table1, group1, calls1, waits1, rseq1, exits1, class1⟩ :=
    ab.tasks tid mid was
  refine ⟨old, origin, space2.trans space1, table2.trans table1, group2.trans group1, ?_, ?_,
    fun none => rseq2 (rseq1 none), ?_, ?_⟩
  · intro entry pending
    obtain ⟨before, current⟩ := calls2 entry pending
    obtain ⟨first, earlier⟩ := calls1 entry before
    exact ⟨first, fun selected => earlier (current selected)⟩
  · exact fun entry waits => waits1 entry (waits2 entry waits)
  · intro work exiting
    obtain ⟨next, later⟩ := exits1 work exiting
    exact exits2 next later
  · rcases class2 with same2 | gone
    · rcases class1 with same1 | ⟨gone, ⟨work, exiting⟩, blank⟩
      · exact .inl (same2.trans same1)
      · right
        refine ⟨?_, exits2 work exiting, same2.trans blank⟩
        cases tabled : c.fileTable? new.fileTable with
        | none => rfl
        | some table =>
          obtain ⟨before, held, _⟩ := bc.tables _ _ tabled
          rw [table2, gone] at held
          cases held
    · exact .inr gone

theorem of_quiet {k u : KernelData} (quiet : Quiet k u) : Departs k u := by
  have lookup (t : Tid) : u.task? t = k.task? t := by simp only [KernelData.task?, quiet.tasks]
  refine ⟨?_, fun old found => ⟨old, (lookup pid1).trans found, rfl, rfl, id, fun present => by
      simpa only [KernelData.fileTable?, quiet.tables] using present⟩,
    .of_eq quiet.tables, quiet.files, quiet.host, ?_, Coverage.Kept.same quiet.tasks quiet.current, .same quiet.tasks⟩
  · intro tid task found
    exact ⟨task, lookup tid ▸ found, rfl, rfl, rfl, fun _ pending => ⟨pending, fun selected =>
      quiet.current ▸ selected⟩, fun _ waits => waits, id, fun work exiting => ⟨work, exiting⟩,
      .inl (quiet.exe _)⟩
  · intro pid g found
    exact ⟨g, by simpa only [KernelData.process?, quiet.processes] using found, rfl, rfl⟩

end Departs

/-! ## The fields across `Departs` -/

theorem ChildGateCalls.of_departs {s u : KernelState} (old : ChildGateCalls s)
    (table : ∀ init, s.external.task? pid1 = some init →
      (s.external.fileTable? init.fileTable).isSome = true)
    (departs : Departs s.external u.external) : ChildGateCalls u := by
  have exe {tid : Tid} {new prev : Task} (found : u.external.task? tid = some new)
      (was : s.external.task? tid = some prev)
      (same : (u.external.space? new.space).bind (·.executable) =
        (s.external.space? prev.space).bind (·.executable)) :
      childExecutable u tid = childExecutable s tid := by
    simp only [childExecutable, found, was, Option.bind_some]
    exact same
  refine ⟨?_, ?_, old.init_of_task (fun new found => ?_), departs.files.execs old.noExec⟩
  · intro tid child ref gate
    obtain ⟨selected, found, pending⟩ := pendingSyscall_lookup ref
    obtain ⟨prev, was, _, _, _, calls, _, _, _, kind⟩ := departs.tasks tid ref.task found
    obtain ⟨before, current⟩ := calls _ pending
    rcases kind with same | ⟨_, ⟨work, exiting⟩, _⟩
    · rw [exe found was same] at gate
      obtain ⟨prior, _, _, entry⟩ := pendingSyscall?_of (current selected) was before
      exact entry ▸ old.pending tid child prior gate
    · rw [pending] at exiting
      cases exiting
  · intro tid new entry child found waits gate
    obtain ⟨prev, was, _, _, _, _, keeps, _, _, kind⟩ := departs.tasks tid new found
    rcases kind with same | ⟨_, ⟨work, exiting⟩, _⟩
    · rw [exe found was same] at gate
      exact old.waiting tid prev entry child was (keeps entry waits) gate
    · rw [exiting] at waits
      rcases waits with ⟨_, bad⟩ | ⟨_, bad⟩ <;> cases bad
  · obtain ⟨prev, was, _, _, _, _, _, _, _, kind⟩ := departs.tasks pid1 new found
    refine ⟨prev, was, ?_⟩
    rcases kind with same | ⟨gone, _⟩
    · exact exe found was same
    · obtain ⟨other, present, _, _, _, kept⟩ := departs.init prev was
      obtain rfl := Option.some.inj (present.symm.trans found)
      have here := kept (table prev was)
      rw [gone] at here
      simp at here

theorem NoRseq.of_departs {s u : KernelState} (old : NoRseq s)
    (departs : Departs s.external u.external) : NoRseq u := by
  intro tid new found
  obtain ⟨prev, was, _, _, _, _, _, unregistered, _⟩ := departs.tasks tid new found
  exact unregistered (old tid prev was)

theorem Departs.ready {k u : KernelData} (departs : Departs k u) (ready : Files.DeliveryReady k) :
    Files.DeliveryReady u :=
  ⟨departs.host ▸ ready.root, by
    obtain ⟨old, was, group⟩ := Option.map_eq_some_iff.mp ready.init
    obtain ⟨new, got, same, _⟩ := departs.init old was
    rw [got, Option.map_some, same, group], by
    intro pid g got sig
    obtain ⟨g0, was, same, _⟩ := departs.groups pid g got
    simpa only [Process.action, same] using ready.actions pid g0 was sig⟩

theorem ChildFdTables.of_departs {s u : KernelState} (old : ChildFdTables s)
    (departs : Departs s.external u.external) : ChildFdTables u := by
  have pipe {target : OpenTarget} (piped : ∃ id, target = .pipe id) : PlainTarget target := by
    obtain ⟨_, rfl⟩ := piped
    exact ⟨nofun, nofun, nofun⟩
  have stdio {fd} {after before : OpenFile} (status : after.status = before.status)
      (target : TargetKept before.target after.target) (held : ChildStdio fd before) :
      ChildStdio fd after := by
    have same := target.eq (pipe held.pipe)
    unfold ChildStdio; rw [status, same]; exact held
  have exe {tid : Tid} {new prev : Task} (found : u.external.task? tid = some new)
      (was : s.external.task? tid = some prev)
      (same : (u.external.space? new.space).bind (·.executable) =
        (s.external.space? prev.space).bind (·.executable)) :
      childExecutable u tid = childExecutable s tid := by
    simp only [childExecutable, found, was, Option.bind_some]
    exact same
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro task table fd entry found tabled slot opened
    obtain ⟨prev, was, _, table', _⟩ := departs.tasks pid1 task found
    obtain ⟨after, live⟩ := Option.isSome_iff_exists.mp opened
    obtain ⟨before, prior, _⟩ := departs.files.opened _ _ live
    obtain ⟨origin, tabledBefore, sub⟩ := departs.tables _ _ tabled
    exact old.parent prev origin fd entry was (table' ▸ tabledBefore) (sub fd entry slot)
      (by rw [prior]; rfl)
  · intro tid task table fd entry file child found gate tabled slot opened
    obtain ⟨prev, was, _, table', _, _, _, _, _, kind⟩ := departs.tasks tid task found
    rcases kind with same | ⟨gone, _⟩
    · rw [exe found was same] at gate
      obtain ⟨before, prior, status, target⟩ := departs.files.opened _ _ opened
      obtain ⟨origin, tabledBefore, sub⟩ := departs.tables _ _ tabled
      obtain ⟨kept, copied⟩ := old.gate tid prev origin fd entry before child was gate
        (table' ▸ tabledBefore) (sub fd entry slot) prior
      refine ⟨fun keep => stdio status target (kept keep), fun closes => ?_⟩
      have copy := copied closes
      have plain : PlainTarget before.target := by
        rcases copy with ⟨_, h | ⟨_, h⟩⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, ⟨_, h⟩, _⟩ <;>
          rw [h] <;> exact ⟨nofun, nofun, nofun⟩
      exact copy.congr status (target.eq plain)
    · rw [gone] at tabled
      cases tabled
  · intro tid fd file child engine held
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
    obtain ⟨task, found, table, tabled, entry, slot, opened⟩ := held
    obtain ⟨prev, was, _, table', _, _, _, _, _, kind⟩ := departs.tasks tid task found
    rcases kind with same | ⟨gone, _⟩
    · rw [exe found was same] at engine
      obtain ⟨before, prior, status, target⟩ := departs.files.opened _ _ opened
      have priorHeld : descriptorFile? s tid fd = some before := by
        simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff]
        obtain ⟨origin, tabledBefore, sub⟩ := departs.tables _ _ tabled
        exact ⟨prev, was, origin, table' ▸ tabledBefore, entry, sub fd entry slot, prior⟩
      rcases old.engine tid fd before child engine priorHeld with held | ⟨high, kinds, mode⟩
      · exact .inl (stdio status target held)
      · have plain : PlainTarget before.target := by
          rcases kinds with h | h <;> rw [h] <;> exact ⟨nofun, nofun, nofun⟩
        exact .inr ⟨high, by rw [target.eq plain]; exact kinds, by rw [status]; exact mode⟩
    · rw [gone] at tabled
      cases tabled
  · intro tid task init child found initFound shared
    obtain ⟨prev, was, _, table, _⟩ := departs.tasks tid task found
    obtain ⟨prevInit, wasInit, _, tableInit, _⟩ := departs.tasks pid1 init initFound
    exact old.own tid prev prevInit child was wasInit (by rw [← table, ← tableInit]; exact shared)

/-- The effect of exit code that satisfies `Departs`. -/
theorem ReplyEffect.of_departs {s : KernelState} {r : Syscalls.Result} (gate : ChildGateCalls s)
    (fds : ChildFdTables s) (rseq : NoRseq s) (ready : Files.DeliveryReady s.external)
    (table : ∀ init, s.external.task? pid1 = some init →
      (s.external.fileTable? init.fileTable).isSome = true)
    (departs : Departs s.external r.kernel)
    (kept : ∀ context fp, r.outcome ≠ .restores context fp) : ReplyEffect s r :=
  ⟨gate.of_departs (u := {s with external := r.kernel}) table departs,
    fds.of_departs (u := {s with external := r.kernel}) departs,
    rseq.of_departs (u := {s with external := r.kernel}) departs, departs.ready ready, kept⟩

/-! ## Task updates of the exit code -/

/-- What a task update of the exit code keeps. -/
def ExitKeeps (old new : Task) : Prop :=
  new.space = old.space ∧ new.fileTable = old.fileTable ∧ new.process = old.process ∧
  (∀ entry, new.phase = .syscall entry → old.phase = .syscall entry) ∧
  (∀ entry, ChildWaiting new.phase entry → ChildWaiting old.phase entry) ∧
  (old.rseq = none → new.rseq = none) ∧
  (∀ work, old.phase = .exiting work → ∃ next, new.phase = .exiting next)

theorem ExitKeeps.refl (t : Task) : ExitKeeps t t :=
  ⟨rfl, rfl, rfl, fun _ pending => pending, fun _ waits => waits, id, fun work exiting => ⟨work, exiting⟩⟩

/-- A task moved to a phase that saves no entry. -/
theorem ExitKeeps.rephase (old : Task) (phase : Task.Phase)
    (calls : ∀ entry, phase ≠ .syscall entry) (waits : ∀ entry, ¬ ChildWaiting phase entry)
    (exits : ∀ work, old.phase = .exiting work → ∃ next, phase = .exiting next) :
    ExitKeeps old { old with phase := phase } :=
  ⟨rfl, rfl, rfl, fun entry pending => (calls entry pending).elim,
    fun entry waiting => (waits entry waiting).elim, id, exits⟩

theorem ExitKeeps.exiting (old : Task) (work : Task.ExitWork) :
    ExitKeeps old { old with phase := .exiting work } :=
  .rephase old _ (fun _ bad => Task.Phase.noConfusion bad)
    (by rintro _ (⟨_, bad⟩ | ⟨_, bad⟩) <;> exact Task.Phase.noConfusion bad) (fun _ _ => ⟨work, rfl⟩)

/-- A change that touches neither the tasks, the address spaces, the descriptor tables nor the
open descriptions, and keeps each surviving group's dispositions and parent. -/
theorem Departs.same {k : KernelData} (u : KernelData)
    (groups : ∀ pid g, u.process? pid = some g → ∃ g0, k.process? pid = some g0 ∧
      g.signalActions = g0.signalActions ∧ g.parentThread = g0.parentThread :=
        by exact fun _ g got => ⟨g, got, rfl, rfl⟩)
    (current : u.current = k.current ∨ u.current = none := by exact .inl rfl)
    (tasks : u.tasks = k.tasks := by rfl) (spaces : u.spaces = k.spaces := by rfl)
    (tables : u.fileTables = k.fileTables := by rfl) (files : u.openFiles = k.openFiles := by rfl)
    (host : u.hostFacts = k.hostFacts := by rfl)
    (execs : k.pendingExecs.isEmpty = true → u.pendingExecs.isEmpty = true := by
      exact fun none => none) : Departs k u := by
  have lookup (t : Tid) : u.task? t = k.task? t := by simp only [KernelData.task?, tasks]
  refine ⟨?_, fun old found => ⟨old, (lookup pid1).trans found, rfl, rfl, id, fun present => by
      simpa only [KernelData.fileTable?, tables] using present⟩, .of_eq tables,
    .of_eq files execs, host, groups, ⟨.of_tasks tasks, fun selected => ?_⟩, .same tasks⟩
  rotate_left
  · rcases current with same | none
    · exact same ▸ selected
    · rw [none] at selected; cases selected
  intro tid task found
  refine ⟨task, lookup tid ▸ found, rfl, rfl, rfl, fun _ pending => ⟨pending, fun selected => ?_⟩,
    fun _ waits => waits, id, fun work exiting => ⟨work, exiting⟩,
    .inl (by simp only [KernelData.space?, spaces])⟩
  rcases current with same | none
  · exact same ▸ selected
  · rw [none] at selected; cases selected

/-- A task update of the exit code. An update of PID 1's task keeps its resources. -/
theorem Departs.modifyTask (k : KernelData) (tid : Tid) (f : Task → Task)
    (keeps : ∀ t, ExitKeeps t (f t))
    (holds : tid ≠ pid1 ∨ ∀ t, (t.holdsResources = true → (f t).holdsResources = true) ∧
      Coverage.PhaseKept t.phase (f t).phase)
    (rows : HandlerTasks k (k.modifyTask tid f) := by
      apply HandlerTasks.modifyTask
      · intro t; repeat' first | rfl | split
      · intro t; repeat' first | exact fun h => h | exact fun h => by cases h | split) :
    Departs k (k.modifyTask tid f) := by
  refine ⟨?_, ?_, .refl _, .refl _, rfl, fun _ g got => ⟨g, got, rfl, rfl⟩, ⟨?_, id⟩, rows⟩
  rotate_left 2
  · rcases holds with child | kept
    · refine .of_lookup ?_
      rw [task?_modifyTask, if_neg child]
    · exact Coverage.Pid1Kept.modifyTask k tid f (fun t => (kept t).2)
  · intro other new found
    rw [task?_modifyTask] at found
    split at found
    · rename_i eq; subst eq
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨space, table, group, calls, waits, rseq, exits⟩ := keeps old
      exact ⟨old, was, space, table, group, fun entry pending => ⟨calls entry pending, id⟩, waits,
        rseq, exits, .inl (by rw [space]; rfl)⟩
    · exact ⟨new, found, rfl, rfl, rfl, fun _ pending => ⟨pending, id⟩, fun _ waits => waits, id,
        fun work exiting => ⟨work, exiting⟩, .inl rfl⟩
  · intro old found
    rw [task?_modifyTask]
    split
    · rename_i eq
      rw [eq, found]
      obtain ⟨_, table, group, _⟩ := keeps old
      refine ⟨f old, rfl, group, table, ?_, fun present => by rw [table]; exact present⟩
      rcases holds with child | kept
      · exact (child eq).elim
      · exact (kept old).1
    · exact ⟨old, found, rfl, rfl, id, id⟩

/-- Deselecting the running task. -/
theorem Departs.uncurrent (k : KernelData) : Departs k { k with current := none } :=
  Departs.same _ (current := .inr rfl)

/-- Selecting a task that has no pending call. -/
theorem Departs.select (k : KernelData) (tid : Tid) (child : tid ≠ pid1)
    (idle : ∀ task entry, k.task? tid = some task → task.phase ≠ .syscall entry) :
    Departs k { k with current := some tid } := by
  refine ⟨fun other task found => ⟨task, found, rfl, rfl, rfl, fun entry pending => ⟨pending, ?_⟩,
    fun _ waits => waits, id, fun work exiting => ⟨work, exiting⟩, .inl rfl⟩,
    fun old found => ⟨old, found, rfl, rfl, id, id⟩, .refl k, .refl k, rfl,
    fun _ g got => ⟨g, got, rfl, rfl⟩,
    ⟨.of_tasks rfl, fun selected => (child (Option.some.inj selected)).elim⟩, .same rfl⟩
  intro selected
  obtain rfl : tid = other := Option.some.inj selected
  exact (idle task entry found pending).elim

/-- The exit code's update of a departing task other than PID 1: a later exit phase, and no task
selected. -/
theorem Departs.advance (k : KernelData) (tid : Tid) (work : Task.ExitWork) (child : tid ≠ pid1) :
    Departs k { k.modifyTask tid (fun t => { t with phase := .exiting work }) with current := none } :=
  (Departs.modifyTask k tid _ (fun t => .exiting t work) (.inl child)).trans (.uncurrent _)

namespace Walk

/-- Exit code: every successful run leaves `Departs`. -/
def Leaves {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last v}, op.run ctx = .ok (v, last) → Departs ctx.kernel last.kernel

namespace Leaves

theorem of_reads {α : Type} {op : SysM α} (reads : Reads op) : Leaves op := by
  intro ctx last v ran
  rw [reads ran]
  exact .refl _

theorem of_quiets {α : Type} {op : SysM α} (quiets : Quiets op) : Leaves op :=
  fun ran => .of_quiet (quiets ran)

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β} (first : Leaves a)
    (rest : ∀ x, Leaves (f x)) : Leaves (a >>= f) := by
  intro ctx last value ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact (first left).trans (rest x right)

theorem ret {α : Type} (x : α) : Leaves (pure x : SysM α) := of_reads (Reads.ret x)

theorem update (f : KernelData → KernelData) (frame : ∀ k, Departs k (f k)) :
    Leaves (modifyKernel f) := by
  rintro ctx _ _ ⟨⟩
  exact frame ctx.kernel

end Leaves

/-- Carried from an earlier kernel: `op` keeps `Departs origin`. -/
def LeavesFrom (origin : KernelData) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last v}, Departs origin ctx.kernel → op.run ctx = .ok (v, last) →
    Departs origin last.kernel

namespace LeavesFrom

theorem of_leaves {k : KernelData} {α : Type} {op : SysM α} (leaves : Leaves op) :
    LeavesFrom k op := fun prior ran => prior.trans (leaves ran)

theorem of_reads {k : KernelData} {α : Type} {op : SysM α} (reads : Reads op) : LeavesFrom k op :=
  of_leaves (Leaves.of_reads reads)

theorem of_quiets {k : KernelData} {α : Type} {op : SysM α} (quiets : Quiets op) :
    LeavesFrom k op := of_leaves (Leaves.of_quiets quiets)

theorem seq {k : KernelData} {α β : Type} {op : SysM α} {f : α → SysM β}
    (first : LeavesFrom k op) (next : ∀ v, LeavesFrom k (f v)) : LeavesFrom k (op >>= f) := by
  intro ctx last value prior ran
  obtain ⟨v, mid, read, rest⟩ := run_bind_ok ran
  exact next v (first prior read) rest

theorem getContext {k : KernelData} {α : Type} (f : Context → SysM α)
    (next : ∀ ctx, Departs k ctx.kernel → LeavesFrom k (f ctx)) : LeavesFrom k (get >>= f) :=
  fun {ctx _ _} prior ran =>
    next ctx prior prior (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem set {k u : KernelData} (frame : Departs k u) : LeavesFrom k (setKernel u) := by
  rintro _ _ _ _ ⟨⟩; exact frame

theorem update {k : KernelData} (f : KernelData → KernelData) (frame : ∀ g, Departs g (f g)) :
    LeavesFrom k (modifyKernel f) := of_leaves (Leaves.update f frame)

theorem branch {k : KernelData} {α : Type} (c : Prop) [Decidable c] (yes no : SysM α)
    (left : LeavesFrom k yes) (right : LeavesFrom k no) : LeavesFrom k (if c then yes else no) := by
  split <;> assumption

theorem leaves {α : Type} {op : SysM α} (carried : ∀ k, LeavesFrom k op) : Leaves op :=
  fun {ctx _ _} ran => carried ctx.kernel (.refl _) ran

end LeavesFrom

/-- One structural step of an exit walk carried from an earlier kernel. -/
macro "leave_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Walk.LeavesFrom.of_reads Walk.Reads.answer
  | with_reducible exact Walk.LeavesFrom.of_reads Walk.Reads.task
  | with_reducible apply Walk.LeavesFrom.of_reads (Walk.Reads.ret _)
  | with_reducible apply Walk.LeavesFrom.of_reads (Walk.Reads.stop _)
  | with_reducible refine Walk.LeavesFrom.getContext _ (fun _ saved => ?_)
  | with_reducible apply Walk.LeavesFrom.branch
  | with_reducible refine Walk.LeavesFrom.seq ?_ (fun _ => ?_)
  | split)

/-! ### User memory -/

theorem Reads.read32 (address : BitVec 64) : Reads (readUser32 address) := by
  unfold readUser32
  repeat' first | with_reducible apply Reads.readBytes | reads_step

theorem Reads.read64 (address : BitVec 64) : Reads (readUser64 address) := by
  unfold readUser64
  repeat' first | with_reducible apply Reads.readBytes | reads_step

theorem QuietFrom.update {k : KernelData} (f : KernelData → KernelData)
    (frame : ∀ g, Quiet g (f g)) : QuietFrom k (modifyKernel f) := by
  rintro ctx _ _ prior ⟨⟩
  exact prior.trans (frame ctx.kernel)

theorem Quiets.write32 (address : BitVec 64) (value : BitVec 32) :
    Quiets (writeUser32 address value) := by
  apply QuietFrom.quiets
  intro k
  unfold writeUser32; rw [ProvableZdr.Gate.LinuxLemmas.writeUserScalar_def]; unfold LinuxUser.Syscalls.failStore
  repeat' first
    | (apply QuietFrom.set; exact Quiet.trans (by assumption) (Quiet.copy_if (by assumption)))
    | with_reducible exact QuietFrom.update _ (fun g => Quiet.failedStore g _ _)
    | with_reducible apply QuietFrom.of_reads (Reads.succeeds _)
    | quiet_step

/-! ### The kernel's own futex wake -/

theorem _root_.ProvableZdr.Gate.Proof.Quiet.futexLookup {k next : KernelData} {task : Task}
    {address : BitVec 64} {shared : Bool} {key : FutexKey}
    (found : Futex.lookup? k task address shared = some (key, next)) : Quiet k next := by
  unfold Futex.lookup? at found
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at found
  obtain ⟨_, _, h⟩ := found
  cases shared with
  | true => cases h; exact .refl _
  | false =>
    simp only [Bool.false_eq_true, ite_false, Option.bind_eq_some_iff] at h
    obtain ⟨sp, _, mapping, _, _, _, _, _, h⟩ := h
    cases kind : mapping.kind <;> simp only [kind, Option.bind_eq_some_iff, Option.some.injEq] at h
    all_goals first
      | contradiction
      | (obtain ⟨_, _, eq⟩ := h; cases eq; exact .refl _)
      | skip
    split at h
    · split at h
      · rw [Option.bind_eq_some_iff] at h
        obtain ⟨u, copy, eq⟩ := h
        cases eq
        simpa [copy] using Quiet.cow_page k task.space (address.toNat / BackingStore.pageSize)
      · cases h; exact .refl _
    · rw [Option.bind_eq_some_iff] at h
      obtain ⟨_, _, eq⟩ := h; cases eq; exact .refl _

/-- A woken futex waiter is parked on its completed call. -/
theorem _root_.ProvableZdr.Gate.Proof.Departs.wakeWaiter (k : KernelData) (tid : Tid) :
    Departs k ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.wakeWaiter))))
  refine Departs.modifyTask k tid _ (fun t => ?_) (.inr fun t => ?_)
  · split
    · rename_i blocked
      exact .rephase t _ (fun _ bad => Task.Phase.noConfusion bad)
        (by rintro _ (⟨_, bad⟩ | ⟨_, bad⟩) <;> exact Task.Phase.noConfusion bad)
        (fun work exiting => by rw [blocked] at exiting; cases exiting)
    · exact .refl t
  · split
    · rename_i blocked
      exact ⟨fun _ => rfl, by
        rw [blocked]
        exact .inr ⟨_, 0, .inr (.inl ⟨_, rfl⟩), rfl⟩⟩
    · exact ⟨id, Coverage.PhaseKept.refl _⟩

theorem Leaves.futexWake (key : FutexKey) (count : Nat) (bitset : BitVec 32) :
    Leaves (Futex.wake key count bitset) := by
  unfold Futex.wake
  refine Leaves.bind (Leaves.of_reads Reads.getState) (fun _ => ?_)
  refine Leaves.bind (Leaves.of_reads (fun ran => LinuxLemmas.Futex.waiterChoice_kernel ran))
    (fun choice => ?_)
  obtain ⟨selected, _, _, _⟩ := choice
  dsimp only
  refine Leaves.bind (Leaves.update _ (fun k => ?_)) (fun _ => Leaves.ret _)
  apply List.foldlRecOn (motive := Departs k) _ _ (.refl _)
  exact fun state prev tid _ => prev.trans (Departs.wakeWaiter state tid)

theorem Reads.futexBacking (space : AddressSpace) (address : BitVec 64) :
    Reads ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.checkBacking)
      space address) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.checkBacking))))
  repeat' reads_step

/-- The kernel wake's key-lookup choice reads the answers only. -/
theorem Reads.kernelWakeChoice : Reads Futex.KernelWakeChoice.read :=
  fun ran => LinuxLemmas.Futex.kernelWakeChoice_kernel ran

theorem Leaves.futexWakeAt (address : BitVec 64) : Leaves (Futex.wakeAt address) := by
  apply LeavesFrom.leaves
  intro k
  unfold Futex.wakeAt
  repeat' first
    | (apply LeavesFrom.set
       exact Departs.trans (by assumption) (.of_quiet (Quiet.futexLookup (by assumption))))
    | with_reducible exact LeavesFrom.of_leaves (Leaves.futexWake ..)
    | with_reducible exact LeavesFrom.of_reads (Reads.futexBacking ..)
    | with_reducible exact LeavesFrom.of_reads Reads.kernelWakeChoice
    | leave_step

/-! ### The cleanup stage -/

theorem Leaves.handleDeath (caller : Tid) (address : BitVec 64) (pi pending : Bool) :
    Leaves ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath)
      caller address pi pending) := by
  apply LeavesFrom.leaves
  intro k
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.handleDeath))))
  repeat' first
    | with_reducible exact LeavesFrom.of_leaves (Leaves.futexWakeAt _)
    | with_reducible exact LeavesFrom.of_reads (Reads.read32 _)
    | with_reducible exact LeavesFrom.of_quiets (Quiets.write32 ..)
    | leave_step

theorem Leaves.robustWalk (caller : Tid) (head offset pending : BitVec 64) (fuel : Nat)
    (tagged : BitVec 64) :
    Leaves ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk)
      caller head offset pending fuel tagged) := by
  apply LeavesFrom.leaves
  intro k
  induction fuel generalizing tagged with
  | zero =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.walk))))
    exact LeavesFrom.of_reads (Reads.ret _)
  | succ fuel ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.walk))))
    repeat' first
      | with_reducible exact ih _
      | with_reducible exact LeavesFrom.of_leaves (Leaves.handleDeath ..)
      | with_reducible exact LeavesFrom.of_reads (Reads.read64 _)
      | leave_step

theorem Leaves.cleanup (tid : Tid) (task : Task) (shared : Bool) :
    Leaves (Exit.cleanup tid task shared) := by
  apply LeavesFrom.leaves
  intro k
  unfold Exit.cleanup Exit.robustCleanup Exit.clearChildTid
  repeat' first
    | with_reducible exact LeavesFrom.of_leaves (Leaves.robustWalk ..)
    | with_reducible exact LeavesFrom.of_leaves (Leaves.handleDeath ..)
    | with_reducible exact LeavesFrom.of_leaves (Leaves.futexWakeAt _)
    | with_reducible exact LeavesFrom.of_reads (Reads.read64 _)
    | with_reducible exact LeavesFrom.of_quiets (Quiets.write32 ..)
    | leave_step

end Walk

/-! ## The release stage -/

namespace Released

/-- The tasks that still hold resources, as `releaseDeparted` reads them. -/
abbrev live (k : KernelData) : List (Tid × Task) :=
  List.filter (fun x => x.snd.holdsResources) k.tasks.toList

/-- What the release of a departing task's resources keeps of the kernel `k` it starts from. An
address space is erased only if it is the departing task's, no live task has it, and the
departing task's descriptor table is gone. -/
structure Inv (k : KernelData) (task : Task) (g : KernelData) : Prop where
  tasks : g.tasks = k.tasks
  processes : g.processes = k.processes
  host : g.hostFacts = k.hostFacts
  current : g.current = k.current
  tables : TablesKept k g
  files : FilesKept k g
  sockets : OnlyVsockSockets g
  spaces : ∀ id, (g.space? id).bind (·.executable) = (k.space? id).bind (·.executable) ∨
    (id = task.space ∧ ((live k).any fun x => x.snd.space == task.space) = false ∧
      g.fileTable? task.fileTable = none ∧ (g.space? id).bind (·.executable) = none)
  rest : ∀ id, id ≠ task.fileTable → (g.fileTable? id).isSome = (k.fileTable? id).isSome

namespace Inv

theorem quiet {k g u : KernelData} {task : Task} (old : Inv k task g) (step : Quiet g u)
    (sockets : OnlyVsockSockets u) : Inv k task u := by
  refine ⟨step.tasks.trans old.tasks, step.processes.trans old.processes, step.host.trans old.host,
    step.current.trans old.current, old.tables.trans (.of_eq step.tables),
    old.files.trans step.files, sockets, fun id => ?_, fun id other => by
      simpa only [KernelData.fileTable?, step.tables] using old.rest id other⟩
  rcases old.spaces id with same | ⟨mine, unshared, gone, blank⟩
  · exact .inl ((step.exe id).trans same)
  · exact .inr ⟨mine, unshared, by simpa only [KernelData.fileTable?, step.tables] using gone,
      (step.exe id).trans blank⟩

/-- A change to no table the invariant reads. -/
theorem plain {k g : KernelData} {task : Task} (old : Inv k task g) (u : KernelData)
    (tasks : u.tasks = g.tasks := by rfl) (processes : u.processes = g.processes := by rfl)
    (host : u.hostFacts = g.hostFacts := by rfl) (current : u.current = g.current := by rfl)
    (tables : u.fileTables = g.fileTables := by rfl) (spaces : u.spaces = g.spaces := by rfl)
    (files : u.openFiles = g.openFiles := by rfl)
    (sockets : ∀ id, u.socket? id = g.socket? id := by intro; rfl)
    (execs : g.pendingExecs.isEmpty = true → u.pendingExecs.isEmpty = true := by
      exact fun none => none) : Inv k task u := by
  refine old.quiet ⟨tasks, processes, host, current, tables, fun id => ?_, .of_eq files execs⟩
    (fun id sock got => old.sockets id sock (sockets id ▸ got))
  simp only [KernelData.space?, spaces]

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- The departing task's table erased, and its space with it when no live task has that space. -/
theorem erased {k g : KernelData} {task : Task} (old : Inv k task g) (u : KernelData)
    (spaces : u.spaces = g.spaces ∨ (u.spaces = g.spaces.erase task.space ∧
      ((live k).any fun x => x.snd.space == task.space) = false))
    (tables : u.fileTables = g.fileTables.erase task.fileTable := by rfl)
    (tasks : u.tasks = g.tasks := by rfl) (processes : u.processes = g.processes := by rfl)
    (host : u.hostFacts = g.hostFacts := by rfl) (current : u.current = g.current := by rfl)
    (files : u.openFiles = g.openFiles := by rfl)
    (sockets : ∀ id, u.socket? id = g.socket? id := by intro; rfl)
    (execs : g.pendingExecs.isEmpty = true → u.pendingExecs.isEmpty = true := by
      exact fun none => none) : Inv k task u := by
  have lookup (other : FileTableId) : u.fileTable? other =
      if compare task.fileTable other = .eq then none else g.fileTable? other := by
    simp only [KernelData.fileTable?, tables, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_erase]
  have gone : u.fileTable? task.fileTable = none := by
    rw [lookup, if_pos Std.ReflCmp.compare_self]
  refine ⟨tasks.trans old.tasks, processes.trans old.processes, host.trans old.host,
    current.trans old.current, old.tables.trans ?_, old.files.trans (.of_eq files execs),
    fun id sock got => old.sockets id sock (sockets id ▸ got), fun sid => ?_, fun other differs => ?_⟩
  rotate_left 2
  · rw [lookup, ← old.rest other differs, if_neg]
    intro eq
    exact differs (Std.LawfulEqCmp.eq_of_compare eq).symm
  · intro other after found
    rw [lookup] at found
    split at found
    · cases found
    · exact ⟨after, found, fun _ _ slot => slot⟩
  · rcases spaces with same | ⟨without, unshared⟩
    · rcases old.spaces sid with kept | ⟨mine, unshared, _, blank⟩
      · exact .inl (by simpa only [KernelData.space?, same] using kept)
      · exact .inr ⟨mine, unshared, gone, by simpa only [KernelData.space?, same] using blank⟩
    · by_cases mine : sid = task.space
      · refine .inr ⟨mine, unshared, gone, ?_⟩
        have erasedSpace : u.space? sid = none := by
          subst mine
          simp only [KernelData.space?, without, Std.TreeMap.get?_eq_getElem?,
            Std.TreeMap.getElem?_erase]
          rw [if_pos Std.ReflCmp.compare_self]
        rw [erasedSpace]
        rfl
      · rcases old.spaces sid with kept | ⟨bad, _⟩
        · left
          rw [← kept]
          simp only [KernelData.space?, without, Std.TreeMap.get?_eq_getElem?,
            Std.TreeMap.getElem?_erase]
          split
          · rename_i eq
            exact (mine (Std.LawfulEqCmp.eq_of_compare eq).symm).elim
          · rfl
        · exact (mine bad).elim

end Inv

/-! ### The loops of `releaseDeparted` -/

class HasKernel (α : Type) where
  kernel : α → KernelData

instance : HasKernel KernelData := ⟨id⟩
instance : HasKernel (KernelData × List Event) := ⟨Prod.fst⟩
instance {α} [HasKernel α] : HasKernel (ForInStep α) :=
  ⟨fun x => match x with | .done a | .yield a => HasKernel.kernel a⟩

/-- Every successful result of `x` holds a kernel that satisfies `P`. -/
def Holds (P : KernelData → Prop) {ε α : Type} [HasKernel α] (x : Except ε α) : Prop :=
  ∀ a, x = .ok a → P (HasKernel.kernel a)

theorem holdsPure {P : KernelData → Prop} {ε α} [HasKernel α] {a : α} (ok : P (HasKernel.kernel a)) :
    Holds P (pure a : Except ε α) := by intro _ h; cases h; exact ok

theorem holdsThrow {P : KernelData → Prop} {ε α} [HasKernel α] (e : ε) :
    Holds P (throw e : Except ε α) := by intro _ h; cases h

theorem holdsThrowBind {P : KernelData → Prop} {ε α β} [HasKernel β] (e : ε) (f : α → Except ε β) :
    Holds P ((throw e : Except ε α) >>= f) := by intro _ h; cases h

theorem holdsBind {P : KernelData → Prop} {ε α β} [HasKernel α] [HasKernel β] {x : Except ε α}
    {f : α → Except ε β} (one : Holds P x)
    (two : ∀ a, P (HasKernel.kernel a) → Holds P (f a)) : Holds P (x >>= f) := by
  intro b ran
  cases v : x with
  | error err => rw [v] at ran; contradiction
  | ok a => rw [v] at ran; exact two a (one _ v) b ran

theorem holdsLoop {P : KernelData → Prop} {ε α β} [HasKernel β] (items : List α) {b : β}
    {f : α → β → Except ε (ForInStep β)} (old : P (HasKernel.kernel b))
    (run : ∀ i a, P (HasKernel.kernel a) → Holds P (f i a)) :
    Holds P (forIn items b f) := by
  induction items generalizing b with
  | nil => simp only [List.forIn_nil]; exact holdsPure old
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply holdsBind (run x b old)
    rintro (z | z) kept
    · exact holdsPure kept
    · exact ih kept

theorem checked {k g : KernelData} {task : Task} (fd : OpenFileId) (old : Inv k task g) :
    Holds (Inv k task) (g.releaseOpenFileChecked fd) := by
  intro u ok
  have okE := KernelData.releaseOpenFileCheckedE_of_ok ok
  exact old.quiet (Quiet.releaseChecked old.sockets okE)
    ((Files.release_open_survivors old.sockets okE).protocols old.sockets)

theorem unchecked {k g : KernelData} {task : Task} (fd : OpenFileId) (old : Inv k task g) :
    Inv k task (g.releaseOpenFile fd) :=
  old.quiet (Quiet.releaseOpenFile_quiet g fd)
    ((Files.release_file_survivors g fd).protocols old.sockets)

set_option maxHeartbeats 1600000 in
/-- The invariant across the release of one departing task whose descriptor table no live task
shares, in a kernel with a live task. -/
theorem release {k u : KernelData} {task : Task} {es : List Event} (sockets : OnlyVsockSockets k)
    (unshared : ((live k).any fun x => x.snd.fileTable == task.fileTable) = false)
    (alive : (live k).isEmpty = false)
    (ran : k.releaseDepartedE [task] = .ok (u, es)) : Inv k task u := by
  have initial : Inv k task k :=
    ⟨rfl, rfl, rfl, rfl, .refl k, .refl k, sockets, fun _ => .inl rfl, fun _ _ => rfl⟩
  obtain ⟨ran, -⟩ := KernelData.releaseDepartedE_ok ran
  apply (show Holds (Inv k task) (k.releaseDeparted [task]) from ?_) u ran
  unfold KernelData.releaseDeparted
  simp only [List.forIn_cons, List.forIn_nil, unshared, alive, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, if_true, if_false]
  repeat' first
    | (apply holdsPure; assumption)
    | apply holdsThrowBind
    | apply holdsThrow
    | (apply checked; assumption)
    | (apply holdsPure; exact unchecked _ (by assumption))
    | (refine holdsLoop _ ?_ (fun item acc h => ?_)
       first
        | assumption
        | exact Inv.erased initial _ (.inl rfl)
        | exact Inv.erased initial _ (.inr ⟨rfl, (Bool.not_eq_true' _).mp (by assumption)⟩))
    | (refine holdsBind ?_ (fun result h => ?_))
    | (apply holdsPure; exact Inv.plain (by assumption) _)
    | split

end Released

/-- The release stage. `tid` is the departing task, at its last stage; every other task holds its
resources and has another descriptor table, and there is one. -/
theorem Departs.released {k u : KernelData} {task dep : Task} {tid : Tid} {work : Task.ExitWork}
    {es : List Event} (sockets : OnlyVsockSockets k) (found : k.task? tid = some dep)
    (table : dep.fileTable = task.fileTable) (phase : dep.phase = .exiting work)
    (final : work.stage = .notify) (child : tid ≠ pid1)
    (others : ∀ other t, other ≠ tid → k.task? other = some t →
      t.holdsResources = true ∧ t.fileTable ≠ task.fileTable)
    (peer : ∃ other t, other ≠ tid ∧ k.task? other = some t)
    (ran : k.releaseDepartedE [task] = .ok (u, es)) : Departs k u := by
  have listed {a : Tid} {b : Task} : (a, b) ∈ k.tasks.toList ↔ k.task? a = some b := by
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?]
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some
  have member {a : Tid} {b : Task} : (a, b) ∈ Released.live k ↔
      k.task? a = some b ∧ b.holdsResources = true := by
    simp only [Released.live, List.mem_filter, listed]
  have spent : dep.holdsResources = false := by
    simp [Task.holdsResources, Task.exitWork, phase, final]
  have unshared : ((Released.live k).any fun x => x.snd.fileTable == task.fileTable) = false := by
    apply List.any_eq_false.mpr
    rintro ⟨a, b⟩ mem
    obtain ⟨was, holds⟩ := member.mp mem
    by_cases self : a = tid
    · subst self
      obtain rfl : dep = b := Option.some.inj (found.symm.trans was)
      rw [spent] at holds
      cases holds
    · simpa using (others a b self was).2
  have alive : (Released.live k).isEmpty = false := by
    obtain ⟨other, t, ne, was⟩ := peer
    have mem := member.mpr ⟨was, (others other t ne was).1⟩
    cases shape : Released.live k with
    | nil => rw [shape] at mem; cases mem
    | cons _ _ => rfl
  have inv := Released.release sockets unshared alive ran
  have lookup (t : Tid) : u.task? t = k.task? t := by simp only [KernelData.task?, inv.tasks]
  refine ⟨?_, fun old was => ⟨old, (lookup pid1).trans was, rfl, rfl, id, fun present => by
      rw [inv.rest _ (others pid1 old (Ne.symm child) was).2]
      exact present⟩, inv.tables, inv.files,
    inv.host, fun pid p got =>
      ⟨p, by simpa only [KernelData.process?, inv.processes] using got, rfl, rfl⟩,
    Coverage.Kept.same inv.tasks inv.current, .same inv.tasks⟩
  intro other new got
  have was : k.task? other = some new := lookup other ▸ got
  refine ⟨new, was, rfl, rfl, rfl, fun _ pending => ⟨pending, fun selected => inv.current ▸ selected⟩,
    fun _ waits => waits, id, fun w exiting => ⟨w, exiting⟩, ?_⟩
  rcases inv.spaces new.space with same | ⟨mine, lonely, gone, blank⟩
  · exact .inl same
  · by_cases self : other = tid
    · subst self
      obtain rfl : dep = new := Option.some.inj (found.symm.trans was)
      exact .inr ⟨table ▸ gone, ⟨work, phase⟩, blank⟩
    · have mem := member.mpr ⟨was, (others other new self was).1⟩
      have bad := List.any_eq_false.mp lonely (other, new) mem
      simp [mine] at bad

/-! ## The notify stage -/

theorem pid_of_compare {a b : ProcessId} (eq : compare a b = .eq) : a = b := by
  cases a with | mk a =>
    cases b with | mk b =>
      simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
      exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)

theorem process?_modifyProcess (k : KernelData) (pid other : ProcessId) (f : Process → Process)
    {g : Process} (got : (k.modifyProcess pid f).process? other = some g) :
    k.process? other = some g ∨ ∃ g0, k.process? other = some g0 ∧ g = f g0 := by
  simp only [KernelData.process?, KernelData.modifyProcess, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify] at got
  split at got
  · obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp got
    refine .inr ⟨old, ?_, rfl⟩
    rename_i eq
    simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?]
    rw [← was]
    congr 1
    exact (pid_of_compare eq).symm
  · exact .inl (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got)

theorem Departs.modifyProcess (k : KernelData) (pid : ProcessId) (f : Process → Process)
    (actions : ∀ p, (f p).signalActions = p.signalActions)
    (parent : ∀ p, (f p).parentThread = p.parentThread) : Departs k (k.modifyProcess pid f) := by
  refine Departs.same _ (fun other g got => ?_)
  rcases process?_modifyProcess k pid other f got with same | ⟨g0, was, rfl⟩
  · exact ⟨g, same, rfl, rfl⟩
  · exact ⟨g0, was, actions g0, parent g0⟩

theorem Departs.eraseProcess {k : KernelData} (u : KernelData) (pid : ProcessId)
    (groups : u.processes = k.processes.erase pid := by rfl)
    (tasks : u.tasks = k.tasks := by rfl) (spaces : u.spaces = k.spaces := by rfl)
    (tables : u.fileTables = k.fileTables := by rfl) (files : u.openFiles = k.openFiles := by rfl)
    (host : u.hostFacts = k.hostFacts := by rfl) (current : u.current = k.current := by rfl)
    (execs : k.pendingExecs.isEmpty = true → u.pendingExecs.isEmpty = true := by
      exact fun none => none) :
    Departs k u := by
  refine Departs.same u (fun other g got => ?_) (.inl current) tasks spaces tables files host execs
  simp only [KernelData.process?, groups, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_erase] at got
  split at got
  · cases got
  · exact ⟨g, by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got, rfl,
      rfl⟩

theorem Departs.mapTasks (k : KernelData) (f : Tid → Task → Task)
    (keeps : ∀ i t, ExitKeeps t (f i t))
    (holds : ∀ i t, (t.holdsResources = true → (f i t).holdsResources = true) ∧
      Coverage.PhaseKept t.phase (f i t).phase)
    (rows : HandlerTasks k { k with tasks := k.tasks.map f } := by
      apply HandlerTasks.mapTasks
      · intro i t; repeat' first | rfl | split
      · intro i t; repeat' first | exact fun h => h | exact fun h => by cases h | split) :
    Departs k { k with tasks := k.tasks.map f } := by
  refine ⟨?_, ?_, .refl _, .refl _, rfl, fun _ g got => ⟨g, got, rfl, rfl⟩, ⟨?_, id⟩, rows⟩
  rotate_left 2
  · intro new found
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at found
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨old, by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using was,
      (holds pid1 old).2⟩
  · intro tid new found
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at found
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨space, table, group, calls, waits, rseq, exits⟩ := keeps tid old
    exact ⟨old, by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using was, space,
      table, group, fun entry pending => ⟨calls entry pending, id⟩, waits, rseq, exits,
      .inl (by rw [space]; rfl)⟩
  · intro old found
    have was : k.tasks[pid1]? = some old := by
      simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using found
    obtain ⟨_, table, group, _⟩ := keeps pid1 old
    refine ⟨f pid1 old, ?_, group, table, (holds pid1 old).1,
      fun present => by rw [table]; exact present⟩
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map, was,
      Option.map_some]

theorem Departs.reapProcess (k : KernelData) (pid : ProcessId) : Departs k (k.reapProcess pid) := by
  refine (Departs.mapTasks k _ (fun i t => ?_) (fun i t => ?_) (.reap k pid)).trans
    (Departs.eraseProcess (k.reapProcess pid) pid)
  rotate_left
  · split
    · split
      · rename_i blocked _
        exact ⟨fun _ => rfl, by rw [blocked]; exact .inl ⟨_, rfl⟩⟩
      · exact ⟨id, Coverage.PhaseKept.refl _⟩
    · exact ⟨id, Coverage.PhaseKept.refl _⟩
  split
  · split
    · rename_i blocked _
      refine ⟨rfl, rfl, rfl, fun _ bad => Task.Phase.noConfusion bad, ?_, id,
        fun work exiting => by rw [blocked] at exiting; cases exiting⟩
      rintro entry (⟨wait, eq⟩ | ⟨code, bad⟩)
      · injection eq with same _
        subst same
        exact .inl ⟨_, blocked⟩
      · exact Task.Phase.noConfusion bad
    · exact .refl t
  · exact .refl t

theorem Departs.prepared {k u : KernelData} {pid : ProcessId} {queue : Bool}
    (ran : k.prepareParentNotification pid = .ok (u, queue)) : Departs k u := by
  unfold KernelData.prepareParentNotification at ran
  dsimp only [pure, bind, Except.bind] at ran
  repeat' first
    | contradiction
    | (cases ran
       first
        | exact .refl _
        | exact Departs.eraseProcess _ pid
        | (split <;> first | exact .refl _ | exact Departs.reapProcess _ _))
    | split at ran

theorem Departs.finished {k u : KernelData} {pid : ProcessId} {status notify : ExitStatus}
    {events : List Event} (ran : k.finishProcess pid status notify = .ok (u, events)) :
    Departs k u := by
  unfold KernelData.finishProcess at ran
  dsimp only [pure, bind, Except.bind] at ran
  split at ran <;> try contradiction
  rename_i result run
  obtain ⟨v, queue⟩ := result
  have first : Departs k (k.modifyProcess pid fun p =>
      { p with groupExit := some status, leaderExitStatus := some notify }) :=
    Departs.modifyProcess k pid _ (fun _ => rfl) (fun _ => rfl)
  have second := Departs.prepared run
  cases queue <;> cases ran
  · exact first.trans second
  · exact (first.trans second).trans (Departs.same _)

open LinuxUserProofs.VM in
/-- The departing task leaves the task table; its group's signal cursor and leader record move. -/
theorem Departs.retired (k : KernelData) (tid : Tid) (pid : ProcessId) (child : tid ≠ pid1) :
    Departs k (retireExitTask k tid pid) ∧
      ∀ other g, (retireExitTask k tid pid).process? other = some g →
        ∃ g0, k.process? other = some g0 ∧ g.parentThread = g0.parentThread := by
  have signal : Departs k (k.retireSignalTarget pid tid) ∧
      ∀ other g, (k.retireSignalTarget pid tid).process? other = some g →
        ∃ g0, k.process? other = some g0 ∧ g.parentThread = g0.parentThread := by
    unfold KernelData.retireSignalTarget
    split
    · exact ⟨.refl _, fun _ g got => ⟨g, got, rfl⟩⟩
    · refine ⟨Departs.modifyProcess _ _ _ (fun _ => rfl) (fun _ => rfl), fun other g got => ?_⟩
      rcases process?_modifyProcess _ _ _ _ got with same | ⟨g0, was, rfl⟩
      · exact ⟨g, same, rfl⟩
      · exact ⟨g0, was, rfl⟩
  have leader (v : KernelData) : Departs v (v.rememberLeader pid) ∧
      ∀ other g, (v.rememberLeader pid).process? other = some g →
        ∃ g0, v.process? other = some g0 ∧ g.parentThread = g0.parentThread := by
    unfold KernelData.rememberLeader
    simp only [Id.run]
    split
    · refine ⟨Departs.modifyProcess _ _ _ (fun _ => rfl) (fun _ => rfl), fun other g got => ?_⟩
      rcases process?_modifyProcess _ _ _ _ got with same | ⟨g0, was, rfl⟩
      · exact ⟨g, same, rfl⟩
      · exact ⟨g0, was, rfl⟩
    · exact ⟨.refl _, fun _ g got => ⟨g, got, rfl⟩⟩
  have tail (mid : KernelData) : Departs mid
      { mid with
        current := none, tasks := mid.tasks.erase tid
        time := { mid.time with observations := mid.time.observations.erase (.threadCpu tid) } } := by
    have lookup (other : Tid) : (mid.tasks.erase tid)[other]? =
        if compare tid other = .eq then none else mid.tasks[other]? := Std.TreeMap.getElem?_erase
    refine ⟨?_, ?_, .refl _, .refl _, rfl, fun _ g got => ⟨g, got, rfl, rfl⟩,
      ⟨.of_lookup ?_, nofun⟩, by
      intro q new hit
      simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, lookup] at hit
      split at hit
      · contradiction
      · exact ⟨new, hit, rfl, id, rfl⟩⟩
    rotate_left 2
    · simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, lookup]
      rw [if_neg]
      intro eq
      exact child ((tid_compare_eq _ _).mp eq)
    · intro other new found
      simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, lookup] at found
      split at found
      · cases found
      · exact ⟨new, by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using found, rfl,
          rfl, rfl, fun _ pending => ⟨pending, nofun⟩, fun _ waits => waits, id,
          fun work exiting => ⟨work, exiting⟩, .inl rfl⟩
    · intro old found
      refine ⟨old, ?_, rfl, rfl, id, id⟩
      simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, lookup]
      rw [if_neg]
      · simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using found
      · intro eq
        exact child ((tid_compare_eq _ _).mp eq)
  dsimp only [retireExitTask]
  split
  · refine ⟨(signal.1.trans (leader _).1).trans (tail _), fun other g got => ?_⟩
    obtain ⟨g1, was1, same1⟩ := (leader _).2 other g got
    obtain ⟨g0, was0, same0⟩ := signal.2 other g1 was1
    exact ⟨g0, was0, same1.trans same0⟩
  · exact ⟨signal.1.trans (tail _), signal.2⟩

/-! ## Committing a group exit -/

private theorem id_loop {P : KernelData → Prop} {α : Type}
    (items : List α) (start : BitVec 64 × KernelData)
    (body : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
    (init : P start.2)
    (each : ∀ x p, P p.2 →
      match body x p with
      | .done k | .yield k => P k.2) :
    P (forIn items start body).2 := by
  induction items generalizing start with
  | nil => exact init
  | cons x xs ih =>
    rw [List.forIn_cons]
    have next := each x start init
    cases tag : body x start with
    | done v => rw [tag] at next; exact next
    | yield v => rw [tag] at next; exact ih _ next

theorem Departs.retarget (k : KernelData) (tid : Tid) (t : Task) (mask : BitVec 64) :
    Departs k (k.retargetSignals tid t mask) := by
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact .refl _
  · apply id_loop (P := Departs k)
    · exact .refl _
    · intro x p kept
      obtain ⟨id, other⟩ := x
      obtain ⟨bits, kernel⟩ := p
      dsimp only
      by_cases noBits : (bits == 0) = true <;>
        simp only [noBits, ite_true, ite_false, Bool.false_eq_true] <;>
        first | exact kept |
        (by_cases wakes : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
          simp only [wakes, ite_true, ite_false, Bool.false_eq_true] <;>
          first | exact kept | exact kept.trans (Departs.modifyTask _ _ _ (fun t => .refl t)
            (.inr fun _ => ⟨fun held => held, Coverage.PhaseKept.refl _⟩)))

/-- A task enters its exit at the cleanup stage, where it still holds its resources. -/
theorem Departs.beginThread (k : KernelData) (tid : Tid) (t : Task) (status : ExitStatus)
    (pf : Bool) : Departs k (Syscalls.Exit.beginThread k tid t status pf) := by
  unfold Syscalls.Exit.beginThread
  dsimp only [Id.run, bind, pure]
  have begun (store : Option (BitVec 64)) (g : KernelData) :
      Departs g (g.modifyTask tid fun x => Rseq.clear { x with
        phase := .exiting ⟨status, .cleanup, store, t.heldWait, pf⟩, pendingSignals := [] }) :=
    Departs.modifyTask g tid _
      (fun x => ⟨rfl, rfl, rfl, fun _ bad => Task.Phase.noConfusion bad,
        by rintro _ (⟨_, bad⟩ | ⟨_, bad⟩) <;> exact Task.Phase.noConfusion bad,
        fun _ => rfl, fun _ _ => ⟨_, rfl⟩⟩)
      (.inr fun _ => ⟨fun _ => rfl, True.intro⟩)
  split
  · exact .refl _
  · have first := Departs.retarget k tid t (~~~t.blockedSignals)
    repeat' first
      | exact first.trans (begun _ _)
      | exact (first.trans (begun _ _)).trans
          (Departs.modifyProcess _ _ _ (fun _ => rfl) (fun _ => rfl))
      | split

theorem Departs.groupThreads (k : KernelData) (threads : List (Tid × Task)) (status : ExitStatus) :
    Departs k (threads.foldl (fun k (id, task) => Exit.beginThread k id task status false) k) := by
  induction threads generalizing k with
  | nil => exact .refl _
  | cons p tail ih => exact (Departs.beginThread k p.1 p.2 status false).trans (ih _)

theorem Departs.commitGroup {ctx last : Context} {pid : ProcessId} {status : ExitStatus}
    {members : List (Tid × Task)}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run
      ctx = .ok (members, last)) :
    members = ctx.kernel.threadsInOrder pid ∧ Departs ctx.kernel last.kernel := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    refine ⟨rfl, ?_⟩
    refine Departs.trans ?_ (Departs.groupThreads _ _ _)
    exact (Departs.same _ (execs := fun none => execs_filter_isEmpty _ _ none)).trans
      (Departs.modifyProcess _ _ _ (fun _ => rfl) (fun _ => rfl))

namespace Walk

/-- Exit code that ends in an outcome: carried from an earlier kernel, it keeps `Departs` and
does not restore a signal frame or execute. -/
def ExitsFrom (origin : KernelData) (op : SysM Outcome) : Prop :=
  ∀ {ctx last out}, Departs origin ctx.kernel → op.run ctx = .ok (out, last) →
    Departs origin last.kernel ∧ NoRestore out

namespace ExitsFrom

theorem seq {k : KernelData} {α : Type} {op : SysM α} {f : α → SysM Outcome}
    (first : LeavesFrom k op) (next : ∀ v, ExitsFrom k (f v)) : ExitsFrom k (op >>= f) := by
  intro ctx last value prior ran
  obtain ⟨v, mid, read, rest⟩ := run_bind_ok ran
  exact next v (first prior read) rest

theorem exits {k : KernelData} : ExitsFrom k (pure Outcome.exits) := by
  rintro _ _ _ prior ⟨⟩
  exact ⟨prior, fun _ _ => nofun, fun _ _ => nofun⟩

theorem branch {k : KernelData} (c : Prop) [Decidable c] (yes no : SysM Outcome)
    (left : ExitsFrom k yes) (right : ExitsFrom k no) : ExitsFrom k (if c then yes else no) := by
  split <;> assumption

end ExitsFrom

open LinuxUserProofs.VM in
theorem retire_sockets (k : KernelData) (tid : Tid) (pid : ProcessId) :
    (retireExitTask k tid pid).sockets = k.sockets := by
  have signal : (k.retireSignalTarget pid tid).sockets = k.sockets := by
    unfold KernelData.retireSignalTarget
    split <;> rfl
  have leader (v : KernelData) : (v.rememberLeader pid).sockets = v.sockets := by
    unfold KernelData.rememberLeader
    simp only [Id.run]
    split <;> rfl
  unfold retireExitTask
  split <;> simp only [leader, signal]

theorem run_liftM_gap {α : Type} {x : Except String α} {ctx last : Context} {v : α}
    (ran : (liftM (Except.mapError Stop.gap x) : SysM α).run ctx = .ok (v, last)) : x = .ok v := by
  cases x with
  | error err => cases ran
  | ok a => cases ran; rfl

/-- Reparenting for a task outside init's group that owns no children returns the kernel it is
given (as `CrossTask.childReparent_run`). -/
theorem reparent_run (k : KernelData) (tid : Tid) (task : Task) (c : Context)
    (child : task.process ≠ .namespaceInit) (empty : k.childrenOf tid = []) :
    ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.reparent) k tid task).run c =
      .ok (k, c) := by
  have ne : (task.process == .namespaceInit) = false := beq_eq_false_iff_ne.mpr child
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.reparent))))
  simp only [ne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, empty, List.isEmpty_nil]
  rfl

set_option maxHeartbeats 800000 in
/-- One stage of the exit of a task other than PID 1, alone in its group and without children:
`Departs`, the outcome is neither a restore nor an exec, and the sockets stay AF_VSOCK. -/
theorem advance_departs {ctx last : Context} {work : Task.ExitWork} {clear : Option Bool}
    {out : Outcome} {tid : Tid} {task : Task} (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work) (child : tid ≠ pid1)
    (group : task.process ≠ .namespaceInit)
    (others : ∀ other t, other ≠ tid → ctx.kernel.task? other = some t →
      t.holdsResources = true ∧ t.fileTable ≠ task.fileTable)
    (peer : ∃ other t, other ≠ tid ∧ ctx.kernel.task? other = some t)
    (parents : ∀ pid g, ctx.kernel.process? pid = some g → g.parentThread ≠ some tid)
    (ran : (Exit.advance work clear).run ctx = .ok (out, last)) :
    (Departs ctx.kernel last.kernel ∧ NoRestore out) ∧ OnlyVsockSockets last.kernel := by
  have whole := ran
  unfold Exit.advance at ran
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
  dsimp only at ran
  cases stage : work.stage with
  | cleanup =>
    rw [stage] at ran
    dsimp only at ran
    refine ⟨?_, Files.exit_cleanup_release work clear (.inl stage) sockets whole⟩
    refine (?walk : ExitsFrom _ _) (.refl _) ran
    repeat' first
      | with_reducible exact ExitsFrom.exits
      | with_reducible exact LeavesFrom.of_quiets (Quiets.write32 ..)
      | with_reducible exact LeavesFrom.of_leaves (Leaves.cleanup ..)
      | exact LeavesFrom.update _ (fun g => Departs.advance g _ _ child)
      | with_reducible apply ExitsFrom.branch
      | with_reducible refine ExitsFrom.seq ?_ (fun _ => ?_)
      | leave_step
  | release =>
    rw [stage] at ran
    dsimp only at ran
    obtain ⟨u, mid, lifted, tail⟩ := run_bind_ok ran
    have released := KernelData.releaseDepartedE_of_ok (run_liftM_gap lifted)
    obtain ⟨_, mid', emitted, rest⟩ := run_bind_ok tail
    cases rest
    rw [setReleased_run] at emitted
    cases emitted
    refine ⟨?_, Files.exit_cleanup_release work clear (.inr stage) sockets whole⟩
    refine ⟨(Departs.advance _ tid { work with stage := .notify } child).trans
      (Departs.released (tid := tid) (task := task) (work := { work with stage := .notify })
        (dep := { task with phase := .exiting { work with stage := .notify } })
        (fun id sock got => sockets id sock got) ?_ rfl rfl rfl child ?_ ?_ released),
      fun _ _ => nofun, fun _ _ => nofun⟩
    · show (KernelData.modifyTask _ tid _).task? tid = _
      rw [task?_modifyTask, if_pos rfl, found]
      rfl
    · intro other t ne was
      refine others other t ne ?_
      have was' : (KernelData.modifyTask _ tid _).task? other = some t := was
      rw [task?_modifyTask, if_neg (fun eq => ne eq.symm)] at was'
      exact was'
    · obtain ⟨other, t, ne, was⟩ := peer
      refine ⟨other, t, ne, ?_⟩
      show (KernelData.modifyTask _ tid _).task? other = some t
      rw [task?_modifyTask, if_neg (fun eq => ne eq.symm)]
      exact was
  | notify =>
    rw [stage] at ran
    dsimp only at ran
    have departs := (Departs.retired ctx.kernel tid task.process child).1
    have childless : (VM.retireExitTask ctx.kernel tid task.process).childrenOf tid = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      rintro ⟨pid, g⟩ member
      letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
      have hit : (VM.retireExitTask ctx.kernel tid task.process).process? pid = some g :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
      obtain ⟨g0, was, same⟩ := (Departs.retired ctx.kernel tid task.process child).2 pid g hit
      have outside := parents pid g0 was
      rw [← same] at outside
      simp [outside]
    obtain ⟨kernel, c3, reparented, rest⟩ := run_bind_ok ran
    have plain := reparent_run (VM.retireExitTask ctx.kernel tid task.process) tid task ctx group
      childless
    obtain ⟨eq3, eq4⟩ : kernel = VM.retireExitTask ctx.kernel tid task.process ∧ c3 = ctx := by
      have both := reparented.symm.trans plain
      injection both with both
      injection both with first second
      exact ⟨first, second⟩
    rw [eq3, eq4] at rest
    clear eq3 eq4 reparented plain
    have quiet : NoRestore Outcome.exits := ⟨fun _ _ => nofun, fun _ _ => nofun⟩
    have retiredSockets : OnlyVsockSockets (VM.retireExitTask ctx.kernel tid task.process) :=
      fun id sock got => sockets id sock (by
        simpa only [KernelData.socket?, retire_sockets] using got)
    split at rest
    · obtain ⟨_, c4, set, tail⟩ := run_bind_ok rest
      cases set
      cases tail
      exact ⟨⟨departs, quiet⟩, retiredSockets⟩
    · obtain ⟨_, c4, checked, more⟩ := run_bind_ok rest
      split at more
      · obtain ⟨pair, c5, finished, more⟩ := run_bind_ok more
        obtain ⟨_, c6, set, tail⟩ := run_bind_ok more
        cases set
        cases tail
        obtain ⟨final, events⟩ := pair
        have done := run_liftM_gap finished
        refine ⟨⟨departs.trans (Departs.finished done), quiet⟩, fun id sock got =>
          retiredSockets id sock ?_⟩
        simpa only [KernelData.socket?, (Files.finish_process_frame done).sockets] using got
      · first
          | cases more
          | (obtain ⟨_, _, bad, _⟩ := run_bind_ok more; cases bad)

/-- A body under a fact of the kernel that stack growth keeps, with a result read off the value
and the last kernel (`Installs.retry_fields` with the value). -/
theorem retry_exit {α : Type} {P : KernelData → Prop} {Q : α → KernelData → Prop} {body : SysM α}
    (grows : ∀ k id start count permissions kind, P k →
      P (StackGrowth.grow k id start count permissions kind))
    (keep : ∀ {ctx last v}, P ctx.kernel → body.run ctx = .ok (v, last) → Q v last.kernel)
    {ctx last : Context} {v : α} (holds : P ctx.kernel)
    (ran : (growingStacks body).run ctx = .ok (v, last)) : Q v last.kernel := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran holds
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ (grows _ _ _ _ _ _ holds) _ ran
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      refine @keep _ mid val ?_ accepted
      exact holds
    · contradiction

/-- An accepted `runOutcome`: the body's run, its outcome and its last kernel. -/
theorem runOutcome_ok {k : KernelData} {answers cpu r} {body : SysM Outcome}
    (done : runOutcome k answers body cpu = .ok r) :
    ∃ last, body.run { kernel := k, answers := answers, cpu := cpu } = .ok (r.outcome, last) ∧
      r.kernel = last.kernel := by
  unfold runOutcome at done
  cases eq : body.run { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
      (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
    dsimp only at done
    split at done
    · first
        | cases done
        | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
    · cases done; exact ⟨ctx, rfl, rfl⟩

/-! ## `exit_group` of a lone child -/

/-- The one child `tid` in a kernel `s` whose only other task is PID 1: it is outside init's
group, PID 1 holds its resources under another descriptor table, and no group names `tid` as its
parent. -/
structure Lone (s : KernelData) (tid : Tid) (task : Task) : Prop where
  child : tid ≠ pid1
  found : s.task? tid = some task
  group : task.process ≠ .namespaceInit
  alone : ∀ other t, s.task? other = some t → other = tid ∨ other = pid1
  init : ∃ init, s.task? pid1 = some init ∧ init.holdsResources = true ∧
    init.fileTable ≠ task.fileTable ∧ init.process ≠ task.process
  parents : ∀ pid g, s.process? pid = some g → g.parentThread ≠ some tid

/-- One exit stage of the lone child, started anywhere `Departs` reaches from `s`. -/
theorem Lone.stage {s : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    {ctx last : Context} {work : Task.ExitWork} {clear : Option Bool} {out : Outcome} {cur : Task}
    (departs : Departs s ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (got : ctx.kernel.task? tid = some cur)
    (phase : cur.phase = .exiting work)
    (ran : (Exit.advance work clear).run ctx = .ok (out, last)) :
    (Departs s last.kernel ∧ NoRestore out) ∧ OnlyVsockSockets last.kernel := by
  obtain ⟨old, was, _, table, group, _⟩ := departs.tasks tid cur got
  obtain rfl : task = old := Option.some.inj (lone.found.symm.trans was)
  obtain ⟨init, initFound, holds, differs, _⟩ := lone.init
  obtain ⟨new, newFound, _, newTable, newHolds, _⟩ := departs.init init initFound
  obtain ⟨⟨step, quiet⟩, socks⟩ := advance_departs sockets current got phase lone.child
    (group ▸ lone.group)
    (fun other t' ne was' => by
      obtain ⟨old', wasOld, _⟩ := departs.tasks other t' was'
      rcases lone.alone other old' wasOld with same | isInit
      · exact (ne same).elim
      · subst isInit
        obtain rfl : new = t' := Option.some.inj (newFound.symm.trans was')
        exact ⟨newHolds holds, by rw [newTable, table]; exact differs⟩)
    ⟨pid1, new, Ne.symm lone.child, newFound⟩
    (fun pid g0 got0 => by
      obtain ⟨g1, was1, _, parent⟩ := departs.groups pid g0 got0
      rw [parent]
      exact lone.parents pid g1 was1)
    ran
  exact ⟨⟨departs.trans step, quiet⟩, socks⟩

/-- A loop whose every step keeps a fact of the kernel. -/
theorem loop_kept {α : Type} {I : KernelData → Prop} (items : List α)
    (f : α → PUnit → SysM (ForInStep PUnit))
    (each : ∀ x ∈ items, ∀ {ctx last : Context} {v}, I ctx.kernel →
      (f x ⟨⟩).run ctx = .ok (v, last) → I last.kernel)
    {ctx last : Context} {v : PUnit} (holds : I ctx.kernel)
    (ran : (forIn items ⟨⟩ f).run ctx = .ok (v, last)) : I last.kernel := by
  induction items generalizing ctx with
  | nil =>
    simp only [List.forIn_nil] at ran
    cases ran
    exact holds
  | cons x xs ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨step, mid, first, rest⟩ := run_bind_ok ran
    have next := each x (List.mem_cons_self ..) holds first
    cases step with
    | done b => cases rest; exact next
    | yield b => exact ih (fun y mem => each y (List.mem_cons_of_mem _ mem)) next rest

theorem Lone.runStages {s : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    {stages : List Task.ExitStage} {clear : Option Bool} {ctx last : Context} {v : Unit}
    (departs : Departs s ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (ran : (Exit.runStages tid stages clear).run ctx = .ok (v, last)) :
    Departs s last.kernel ∧ OnlyVsockSockets last.kernel := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, mid, looped, tail⟩ := run_bind_ok ran
  cases tail
  refine loop_kept (I := fun g => Departs s g ∧ OnlyVsockSockets g) _ _
    (fun due _ c l v inv body => ?_) ⟨departs, sockets⟩ looped
  have body := Transfers.run_get_bind body
  try dsimp only at body
  split at body
  · rename_i work heq
    split at body
    · obtain ⟨_, c1, set, rest⟩ := run_bind_ok body
      cases set
      obtain ⟨_, c2, advanced, tail⟩ := run_bind_ok rest
      cases tail
      obtain ⟨cur, got, exiting⟩ : ∃ cur, c.kernel.task? tid = some cur ∧
          cur.phase = .exiting work := by
        cases found : c.kernel.task? tid with
        | none => rw [found] at heq; cases heq
        | some cur =>
          rw [found] at heq
          simp only [Option.bind_some] at heq
          refine ⟨cur, rfl, ?_⟩
          unfold Task.exitWork at heq
          split at heq
          · rename_i w ph; cases heq; exact ph
          · cases heq
      have selected := Departs.select c.kernel tid lone.child (fun t e f ph => by
        obtain rfl := Option.some.inj (got.symm.trans f)
        rw [exiting] at ph
        cases ph)
      obtain ⟨⟨reached, _⟩, socks⟩ := lone.stage
        (ctx := { c with kernel := { c.kernel with current := some tid } })
        (inv.1.trans selected) (fun id sock g => inv.2 id sock g) rfl got exiting advanced
      exact ⟨reached, socks⟩
    · cases body; exact inv
  · cases body; exact inv

theorem Reads.yieldChoice : Reads Exit.YieldChoice.read :=
  fun ran => ProvableZdr.Gate.LinuxLemmas.Execve.Reads.yieldChoice ran

theorem Reads.lastHolder (externalUser : Bool) (holders : List Tid) :
    Reads (Exit.LastHolderChoice.read externalUser holders) := by
  unfold Exit.LastHolderChoice.read
  repeat' reads_step

theorem run_unless {α β : Type} {c : Prop} [Decidable c] {err : Stop} {f : α → SysM β}
    {y : SysM β} {ctx last : Context} {v : β}
    (ran : (if c then (throw err : SysM α) >>= f else y).run ctx = .ok (v, last)) :
    y.run ctx = .ok (v, last) := by
  split at ran
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
    cases bad
  · exact ran

set_option maxHeartbeats 800000 in
/-- `exit_group` by the lone child: its group's exit is committed and, unless the reply yields,
its stages run in place. No other task belongs to its group. -/
theorem Lone.exitGroup {s : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    {status : BitVec 32} {ctx last : Context} {out : Outcome}
    (start : Quiet s ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid)
    (ran : (Exit.group status).run ctx = .ok (out, last)) :
    Departs s last.kernel ∧ NoRestore out := by
  have quiet : NoRestore Outcome.exits := ⟨fun _ _ => nofun, fun _ _ => nofun⟩
  have lookup (t : Tid) : ctx.kernel.task? t = s.task? t := by
    simp only [KernelData.task?, start.tasks]
  unfold Exit.group at ran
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
    simpa [KernelData.currentTask?, current, lookup, lone.found] using cur
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  obtain ⟨_, c3, checked, ran⟩ := run_bind_ok ran
  rw [Files.check_init_exit_eq] at checked
  cases allowed : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at checked; contradiction
  | ok unit =>
    simp only [allowed, liftRequire] at checked
    cases checked
    obtain ⟨members, c4, committed, ran⟩ := run_bind_ok ran
    obtain ⟨memEq, departs⟩ := Departs.commitGroup committed
    have copied := (Files.commit_group_frame committed).2
    have socks4 : OnlyVsockSockets c4.kernel := fun id sock got =>
      sockets id sock (by simpa only [KernelData.socket?, copied.sockets] using got)
    have reached4 : Departs s c4.kernel := (Departs.of_quiet start).trans departs
    have ran := run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    have same5 := Reads.yieldChoice asked
    split at ran
    · obtain ⟨_, c6, set, tail⟩ := run_bind_ok ran
      cases set
      cases tail
      refine ⟨reached4.trans ?_, quiet⟩
      rw [← same5]
      exact Departs.uncurrent _
    · have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨choice, c6, read, ran⟩ := run_bind_ok ran
      have same6 := Reads.lastHolder _ _ read
      have reached6 : Departs s c6.kernel := by rw [same6, same5]; exact reached4
      have socks6 : OnlyVsockSockets c6.kernel := by rw [same6, same5]; exact socks4
      have others : ∀ x ∈ c5.kernel.tasks.toList,
          (x.fst != tid && members.any fun m => m.fst == x.fst) = false := by
        intro x _
        by_cases self : x.fst = tid
        · simp [self]
        · have none : (members.any fun m => m.fst == x.fst) = false := by
            apply List.any_eq_false.mpr
            rintro ⟨a, b⟩ mem
            rw [memEq] at mem
            unfold KernelData.threadsInOrder at mem
            obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
            have was : s.task? a = some b := by
              rw [← lookup]
              simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
                Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
            have same : b.process = task.process := by simpa using grouped
            rcases lone.alone a b was with mine | isInit
            · subst mine
              simp only [beq_iff_eq]
              exact fun eq => self eq.symm
            · obtain ⟨init, initFound, _, _, apart⟩ := lone.init
              subst isInit
              obtain rfl : init = b := Option.some.inj (initFound.symm.trans was)
              exact (apart same).elim
          simp [none]
      have finish : ∀ {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome},
          Departs s c.kernel → OnlyVsockSockets c.kernel → c.kernel = c5.kernel →
          (∀ x r, (x.fst != tid && members.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit)) →
          (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l) →
          Departs s l.kernel ∧ NoRestore o := by
        intro clear f c l o reached socks _ idle body
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        obtain ⟨arrived, _⟩ := lone.runStages reached socks staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        refine ⟨loop_kept (I := fun g => Departs s g) _ _ (fun x mem c l v inv step => ?_) arrived
          looped, quiet⟩
        rw [idle x ⟨⟩ (others x mem)] at step
        cases step
        exact inv
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish reached6 socks6 same6
        (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran

end Walk

end ProvableZdr.Gate.Proof
