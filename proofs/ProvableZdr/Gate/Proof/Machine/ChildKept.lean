import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Gate.Proof.Files.Schedule
import ProvableZdr.Gate.Proof.Files.DefaultRun

/-! # The kernel relation the child fields are framed by

`ChildKept k u` says that `u` differs from `k` in nothing the gate half of `ChildCalls` or
`ChildFds` reads: the executables of the address spaces, the descriptor tables and the open
descriptions are the same, no task appears, no task gains a saved syscall entry, and a task
with a pending call that is current was current before. Scheduling,
default signal delivery, the fatal exit queue and every part of an instruction attempt satisfy it;
the proofs follow `Files/Schedule.lean`, `Files/DefaultDelivery.lean` and `Files/FatalStep.lean`,
which frame the filesystem and the sockets the same way. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A task update the child fields cannot see: the same address space and descriptor table, no
saved syscall entry that was not saved before, and no rseq registration that was not there. -/
def TaskKeeps (old new : Task) : Prop :=
  new.space = old.space ∧ new.fileTable = old.fileTable ∧
    (∀ entry, new.phase = .syscall entry → old.phase = .syscall entry) ∧
    (∀ entry, ChildWaiting new.phase entry → ChildWaiting old.phase entry) ∧
    (old.rseq = none → new.rseq = none)

theorem TaskKeeps.refl (t : Task) : TaskKeeps t t :=
  ⟨rfl, rfl, fun _ pending => pending, fun _ waits => waits, fun none => none⟩

theorem TaskKeeps.trans {a b c : Task} (ab : TaskKeeps a b) (bc : TaskKeeps b c) : TaskKeeps a c :=
  ⟨bc.1.trans ab.1, bc.2.1.trans ab.2.1, fun entry pending => ab.2.2.1 entry (bc.2.2.1 entry pending),
    fun entry waits => ab.2.2.2.1 entry (bc.2.2.2.1 entry waits),
    fun none => bc.2.2.2.2 (ab.2.2.2.2 none)⟩

/-- Discharge `TaskKeeps t t'` for an update that keeps the phase or moves to one with no entry,
and keeps the rseq registration or clears it. -/
local macro "task_keeps" : tactic => `(tactic|
  first
  | exact TaskKeeps.refl _
  | exact ⟨rfl, rfl, fun _ pending => pending, fun _ waits => waits, by
      first | exact fun none => none | exact fun _ => rfl⟩
  | exact ⟨rfl, rfl, fun _ pending => Task.Phase.noConfusion pending, fun _ waits => by
      rcases waits with ⟨_, waits⟩ | ⟨_, waits⟩ <;> exact Task.Phase.noConfusion waits, by
      first | exact fun none => none | exact fun _ => rfl⟩)

/-- Discharge "this phase is not a pending call". -/
local macro "no_call" : tactic => `(tactic| exact fun _ pending => Task.Phase.noConfusion pending)

theorem TaskKeeps.scheduleRefresh (t : Task) (context : Machine.ThreadContext) :
    TaskKeeps t {Rseq.scheduleRefresh t with phase := .parked context} :=
  ⟨rfl, rfl, fun _ pending => Task.Phase.noConfusion pending, fun _ waits => by
    rcases waits with ⟨_, waits⟩ | ⟨_, waits⟩ <;> exact Task.Phase.noConfusion waits,
    fun none => none⟩

/-- The same target, up to the payload of a description that carries its state in its target:
an epoll instance, an eventfd counter, a timerfd. -/
def TargetKept (before after : OpenTarget) : Prop :=
  after = before ∨ (∃ a b, after = .epoll a ∧ before = .epoll b) ∨
    (∃ a b, after = .eventfd a ∧ before = .eventfd b) ∨
    (∃ a b, after = .timerfd a ∧ before = .timerfd b)

/-- A target with no payload: every kind the child fields name. -/
def PlainTarget (target : OpenTarget) : Prop :=
  (∀ state, target ≠ .epoll state) ∧ (∀ state, target ≠ .eventfd state) ∧
    ∀ state, target ≠ .timerfd state

theorem TargetKept.refl (target : OpenTarget) : TargetKept target target := .inl rfl

theorem TargetKept.eq {before after : OpenTarget} (kept : TargetKept before after)
    (plain : PlainTarget before) : after = before := by
  rcases kept with same | ⟨_, b, _, bad⟩ | ⟨_, b, _, bad⟩ | ⟨_, b, _, bad⟩
  · exact same
  · exact (plain.1 b bad).elim
  · exact (plain.2.1 b bad).elim
  · exact (plain.2.2 b bad).elim

theorem TargetKept.trans {a b c : OpenTarget} (ab : TargetKept a b) (bc : TargetKept b c) :
    TargetKept a c := by
  rcases bc with rfl | ⟨x, y, late, mid⟩ | ⟨x, y, late, mid⟩ | ⟨x, y, late, mid⟩
  · exact ab
  · rcases ab with early | ⟨_, z, _, early⟩ | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩
    · exact .inr (.inl ⟨x, y, late, early ▸ mid⟩)
    · exact .inr (.inl ⟨x, z, late, early⟩)
    · rw [mid] at bad; contradiction
    · rw [mid] at bad; contradiction
  · rcases ab with early | ⟨_, _, bad, _⟩ | ⟨_, z, _, early⟩ | ⟨_, _, bad, _⟩
    · exact .inr (.inr (.inl ⟨x, y, late, early ▸ mid⟩))
    · rw [mid] at bad; contradiction
    · exact .inr (.inr (.inl ⟨x, z, late, early⟩))
    · rw [mid] at bad; contradiction
  · rcases ab with early | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, z, _, early⟩
    · exact .inr (.inr (.inr ⟨x, y, late, early ▸ mid⟩))
    · rw [mid] at bad; contradiction
    · rw [mid] at bad; contradiction
    · exact .inr (.inr (.inr ⟨x, z, late, early⟩))

/-- No new open description, and each surviving one keeps its status and its target
(`TargetKept`). Offsets may move and descriptions may be released. Every frame of the child
fields carries this relation, so it also records that no pending `execve` appears: a task in
`Task.Phase.exec` has one (`KernelData.tasksValid`), and only an `execve` with live peers adds
one. -/
def FilesKept (k u : KernelData) : Prop :=
  (∀ id after, u.openFiles.openFiles.get? id = some after →
    ∃ before, k.openFiles.openFiles.get? id = some before ∧ after.status = before.status ∧
      TargetKept before.target after.target) ∧
  (k.pendingExecs.isEmpty = true → u.pendingExecs.isEmpty = true)

theorem FilesKept.opened {k u : KernelData} (kept : FilesKept k u) :
    ∀ id after, u.openFiles.openFiles.get? id = some after →
      ∃ before, k.openFiles.openFiles.get? id = some before ∧ after.status = before.status ∧
        TargetKept before.target after.target := kept.1

theorem FilesKept.execs {k u : KernelData} (kept : FilesKept k u) :
    k.pendingExecs.isEmpty = true → u.pendingExecs.isEmpty = true := kept.2

theorem FilesKept.refl (k : KernelData) : FilesKept k k :=
  ⟨fun _ file found => ⟨file, found, rfl, .refl _⟩, fun none => none⟩

theorem FilesKept.of_eq {k u : KernelData} (files : u.openFiles = k.openFiles)
    (execs : k.pendingExecs.isEmpty = true → u.pendingExecs.isEmpty = true := by
      exact fun none => none) :
    FilesKept k u :=
  ⟨fun _ file found => ⟨file, files ▸ found, rfl, .refl _⟩, execs⟩

/-- Dropping pending execs leaves none where there was none. -/
theorem execs_filter_isEmpty (t : Std.TreeMap Tid PendingExec compare)
    (f : Tid → PendingExec → Bool) (empty : t.isEmpty = true) : (t.filter f).isEmpty = true := by
  rw [Std.TreeMap.isEmpty_eq_size_eq_zero] at empty ⊢
  have le := Std.TreeMap.size_filter_le_size (t := t) (f := f)
  simp only [beq_iff_eq] at empty ⊢
  omega

theorem execs_erase_isEmpty (t : Std.TreeMap Tid PendingExec compare) (k : Tid)
    (empty : t.isEmpty = true) : (t.erase k).isEmpty = true := by
  rw [Std.TreeMap.isEmpty_erase, empty]
  rfl

theorem FilesKept.trans {a b c : KernelData} (ab : FilesKept a b) (bc : FilesKept b c) :
    FilesKept a c := by
  refine ⟨?_, fun none => bc.execs (ab.execs none)⟩
  intro id last found
  obtain ⟨mid, was, status, target⟩ := bc.opened id last found
  obtain ⟨first, origin, status', target'⟩ := ab.opened id mid was
  exact ⟨first, origin, status.trans status', target'.trans target⟩

/-- No new descriptor table, and no table gains a descriptor or renames one: a table may be
released and a descriptor closed. -/
def TablesKept (k u : KernelData) : Prop :=
  ∀ id after, u.fileTable? id = some after → ∃ before, k.fileTable? id = some before ∧
    ∀ fd entry, after.descriptors.get? fd = some entry → before.descriptors.get? fd = some entry

theorem TablesKept.refl (k : KernelData) : TablesKept k k :=
  fun _ table found => ⟨table, found, fun _ _ slot => slot⟩

theorem TablesKept.of_eq {k u : KernelData} (tables : u.fileTables = k.fileTables) :
    TablesKept k u := by
  intro id table found
  exact ⟨table, by simpa only [KernelData.fileTable?, tables] using found, fun _ _ slot => slot⟩

theorem TablesKept.trans {a b c : KernelData} (ab : TablesKept a b) (bc : TablesKept b c) :
    TablesKept a c := by
  intro id last found
  obtain ⟨mid, was, late⟩ := bc id last found
  obtain ⟨first, origin, early⟩ := ab id mid was
  exact ⟨first, origin, fun fd entry slot => early fd entry (late fd entry slot)⟩

structure ChildKept (k u : KernelData) : Prop where
  exe : ∀ id, (u.space? id).bind (·.executable) = (k.space? id).bind (·.executable)
  tables : TablesKept k u
  files : FilesKept k u
  tasks : ∀ tid new, u.task? tid = some new → ∃ old, k.task? tid = some old ∧ TaskKeeps old new
  called : ∀ tid new entry, u.task? tid = some new → new.phase = .syscall entry →
    u.current = some tid → k.current = some tid

namespace ChildKept

theorem refl (k : KernelData) : ChildKept k k :=
  ⟨fun _ => rfl, .refl _, .refl _, fun _ t found => ⟨t, found, .refl t⟩, fun _ _ _ _ _ selected => selected⟩

theorem trans {a b c : KernelData} (ab : ChildKept a b) (bc : ChildKept b c) : ChildKept a c := by
  refine ⟨fun id => (bc.exe id).trans (ab.exe id), ab.tables.trans bc.tables,
    ab.files.trans bc.files, ?_, ?_⟩
  · intro tid new found
    obtain ⟨mid, was, late⟩ := bc.tasks tid new found
    obtain ⟨old, first, early⟩ := ab.tasks tid mid was
    exact ⟨old, first, early.trans late⟩
  · intro tid new entry found pending selected
    obtain ⟨mid, was, late⟩ := bc.tasks tid new found
    exact ab.called tid mid entry was (late.2.2.1 entry pending)
      (bc.called tid new entry found pending selected)

/-- A change outside the four tables. -/
theorem same {k u : KernelData} (tasks : u.tasks = k.tasks) (spaces : u.spaces = k.spaces)
    (tables : u.fileTables = k.fileTables) (files : u.openFiles = k.openFiles)
    (current : u.current = k.current)
    (execs : k.pendingExecs.isEmpty = true → u.pendingExecs.isEmpty = true := by
      exact fun none => none) :
    ChildKept k u := by
  refine ⟨fun id => by simp only [KernelData.space?, spaces], .of_eq tables, .of_eq files execs, ?_,
    fun _ _ _ _ _ selected => current ▸ selected⟩
  intro tid new found
  exact ⟨new, by simpa only [KernelData.task?, tasks] using found, .refl _⟩

theorem modifyTask (k : KernelData) (tid : Tid) (f : Task → Task)
    (keeps : ∀ t, TaskKeeps t (f t)) : ChildKept k (k.modifyTask tid f) := by
  refine ⟨fun _ => rfl, .refl _, .refl _, ?_, fun _ _ _ _ _ selected => selected⟩
  intro other new found
  rw [task?_modifyTask] at found
  split at found
  · rename_i eq; subst eq
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨old, was, keeps old⟩
  · exact ⟨new, found, .refl _⟩

/-- Replace a task of the successor by one that keeps what the source's task had and holds no
pending call. -/
theorem setTask {k u : KernelData} {tid : Tid} {old : Task} (prior : ChildKept k u) (new : Task)
    (found : k.task? tid = some old) (keeps : TaskKeeps old new)
    (quiet : ∀ entry, new.phase ≠ .syscall entry) : ChildKept k (u.setTask tid new) := by
  refine ⟨prior.exe, prior.tables, prior.files, ?_, ?_⟩
  · intro other task present
    rw [task?_setTask] at present
    split at present
    · rename_i eq; subst eq
      cases present
      exact ⟨old, found, keeps⟩
    · exact prior.tasks other task present
  · intro other task entry present pending selected
    rw [task?_setTask] at present
    split at present
    · cases present; exact (quiet entry pending).elim
    · exact prior.called other task entry present pending selected

/-- Replace a task in place; the current task does not change. -/
theorem setTask_here {k : KernelData} {tid : Tid} {old : Task} (new : Task)
    (found : k.task? tid = some old) (keeps : TaskKeeps old new) : ChildKept k (k.setTask tid new) := by
  refine ⟨fun _ => rfl, .refl _, .refl _, ?_, fun _ _ _ _ _ selected => selected⟩
  intro other task present
  rw [task?_setTask] at present
  split at present
  · rename_i eq; subst eq
    cases present
    exact ⟨old, found, keeps⟩
  · exact ⟨task, present, .refl _⟩

theorem modifyProcess (k : KernelData) (id : ProcessId) (f : Process → Process) :
    ChildKept k (k.modifyProcess id f) := same rfl rfl rfl rfl rfl

theorem backing (k : KernelData) (b : BackingStore) : ChildKept k {k with backing := b} :=
  same rfl rfl rfl rfl rfl

/-- Select another task, or none: no task with a pending call becomes current. -/
theorem current (k : KernelData) (c : Option Tid)
    (quiet : ∀ tid task entry, k.task? tid = some task → task.phase = .syscall entry →
      c = some tid → k.current = some tid) : ChildKept k {k with current := c} :=
  ⟨fun _ => rfl, .refl _, .refl _, fun _ t found => ⟨t, found, .refl t⟩, quiet⟩

theorem modifySpace (k : KernelData) (id : AddressSpaceId) (f : AddressSpace → AddressSpace)
    (keeps : ∀ space, (f space).executable = space.executable) :
    ChildKept k (k.modifySpace id f) := by
  refine ⟨?_, .refl _, .refl _, fun _ t found => ⟨t, found, .refl t⟩, fun _ _ _ _ _ selected => selected⟩
  intro other
  simp only [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify]
  split
  · rename_i eq
    rw [← Std.TreeMap.getElem?_congr eq]
    cases k.spaces[id]? with
    | none => rfl
    | some space => simp [keeps space]
  · rfl

theorem cow_page (k : KernelData) (sid : AddressSpaceId) (page : Nat) :
    ChildKept k ((k.copyFilePage sid page).getD k) := by
  cases h : k.copyFilePage sid page with
  | none => exact .refl k
  | some next =>
    unfold KernelData.copyFilePage at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨sp, _, ⟨mapping, b⟩, _, eq⟩ := h
    cases eq
    exact (backing k b).trans (modifySpace _ _ _ (fun _ => rfl))

theorem cow_pages (k : KernelData) (sid : AddressSpaceId) (address count : Nat) :
    ChildKept k (k.copyFilePages sid address count) := by
  have go (page pages : Nat) (base : KernelData) :
      ChildKept base (KernelData.copyFilePages.go sid base page pages) := by
    induction pages generalizing page base with
    | zero => exact .refl _
    | succ _ ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | exact ChildKept.refl _ | exact (cow_page _ _ _).trans (ih _ _) | split
  unfold KernelData.copyFilePages
  split <;> first | exact ChildKept.refl _ | apply go

theorem copy {k next : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some next) :
    ChildKept k next := by
  unfold KernelData.copyToUser at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨task, _, space, _, b, _, rfl⟩ := ok
  exact (cow_pages k task.space addr bytes.length).trans (backing _ b)

/-! ## An instruction attempt -/

theorem generated {k u : KernelData} (frame : Files.GeneratedExternal k u) : ChildKept k u := by
  obtain ⟨b, change⟩ := frame.changes
  rcases change with rfl | ⟨tid, t, trap, _, found, _, rfl⟩
  · exact backing k b
  · exact (backing k b).setTask _ found (by task_keeps) (by no_call)

private theorem unmapPages_executable (space : AddressSpace) (start count : Nat) :
    (space.unmapPages start count).executable = space.executable := by
  unfold AddressSpace.unmapPages
  split <;> rfl

private theorem mapRegion_executable (space : AddressSpace) (start : Nat)
    (region : AddressSpace.Region) (pageAt : Nat → AddressSpace.Page) :
    (space.mapRegion start region pageAt).executable = space.executable := by
  unfold AddressSpace.mapRegion
  split
  · rfl
  · exact unmapPages_executable space start region.pageCount

private theorem allocated (k : KernelData) (count : Nat) : ChildKept k (k.allocateZeroed count).2 :=
  same rfl rfl rfl rfl rfl

private theorem repaired {k u : KernelData} {tid trap}
    (ran : Attempt.repairWrite? k tid trap = some u) : ChildKept k u := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
  obtain ⟨_, _, t, _, m, _, _, _, after, copied, rfl⟩ := ran
  have kept := cow_page k t.space (trap.cr2.toNat / BackingStore.pageSize)
  rw [copied, Option.getD_some] at kept
  exact kept.trans (modifyTask _ _ _ (fun _ => by task_keeps))

private theorem grown {k u : KernelData} {tid trap fails}
    (ran : Attempt.growStack? k tid trap fails = some u) : ChildKept k u := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := growStack?_eq_some ran
  refine ChildKept.trans ?_ (modifyTask _ _ _ (fun _ => by task_keeps))
  unfold StackGrowth.grow
  split
  · exact .refl _
  · refine ChildKept.trans ?_ (modifySpace _ _ _ ?_)
    · unfold KernelData.mapFreshPages
      exact (allocated k _).trans
        (modifySpace (k.allocateZeroed _).2 _ _ (fun space => mapRegion_executable space _ _ _))
    · intro space
      split
      · dsimp only
        split <;> rfl
      · rfl

/-- The whole attempt: the generated step, each copy-on-write repair and each stack growth. -/
theorem attempt (platform : Files.GeneratedPlatformFrame) {s u : KernelState} {tid}
    (i : StepInputs) (task : KernelData.UserExecution s.external tid)
    (found : (Attempt.run P s task i = .completed u) ∨ (Attempt.run P s task i = .syscall u) ∨
      (∃ trap, Attempt.run P s task i = .trap trap u)) : ChildKept s.external u.external :=
  Files.attempt_relation ChildKept ChildKept.trans
    (fun s u tsc fault step => generated (platform s u tsc fault step)) repaired grown i task found

/-! ## The fatal exit queue -/

private theorem process_loop {initial : KernelData} {α : Type}
    (items : List α) (start : BitVec 64 × KernelData)
    (body : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
    (init : ChildKept initial start.2)
    (each : ∀ x p, ChildKept initial p.2 →
      match body x p with
      | .done k | .yield k => ChildKept initial k.2) :
    ChildKept initial (forIn items start body).2 := by
  induction items generalizing start with
  | nil => exact init
  | cons x xs ih =>
    rw [List.forIn_cons]
    have next := each x start init
    cases tag : body x start with
    | done v => rw [tag] at next; exact next
    | yield v => rw [tag] at next; exact ih _ next

theorem retarget (k : KernelData) (tid t mask) : ChildKept k (k.retargetSignals tid t mask) := by
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact .refl _
  · apply process_loop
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
          first | exact kept | exact kept.trans (modifyTask _ _ _ (fun _ => by task_keeps)))

theorem begin_thread (k : KernelData) (tid t status pf) :
    ChildKept k (Syscalls.Exit.beginThread k tid t status pf) := by
  unfold Syscalls.Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact .refl _
  · have first := retarget k tid t (~~~t.blockedSignals)
    repeat' first
      | exact first.trans (modifyTask _ _ _ (fun _ => by task_keeps))
      | exact (first.trans (modifyTask _ _ _ (fun _ => by task_keeps))).trans (modifyProcess _ _ _)
      | split

private theorem group_threads (k : KernelData) (threads : List (Tid × Task)) (status : ExitStatus) :
    ChildKept k (threads.foldl (fun k (id, task) => Exit.beginThread k id task status false) k) := by
  induction threads generalizing k with
  | nil => exact .refl _
  | cons p tail ih => exact (begin_thread k p.1 p.2 status false).trans (ih _)

theorem commit_group {ctx last : Context} {pid status members}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx =
      .ok (members, last)) :
    members = ctx.kernel.threadsInOrder pid ∧ ChildKept ctx.kernel last.kernel := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    refine ⟨rfl, ?_⟩
    refine ChildKept.trans ?_ (group_threads _ _ _)
    exact same rfl rfl rfl rfl rfl (fun none => execs_filter_isEmpty _ _ none)

theorem retarget_count (k : KernelData) (tid task mask) :
    (k.retargetSignals tid task mask).tasks.size = k.tasks.size := by
  have loop {α : Type} (xs : List α) (p : BitVec 64 × KernelData)
      (f : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
      (each : ∀ x v, match f x v with
        | .done w | .yield w => w.2.tasks.size = v.2.tasks.size) :
      (forIn xs p f).2.tasks.size = p.2.tasks.size := by
    induction xs generalizing p with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forIn_cons]
      have kept := each x p
      cases eq : f x p with
      | done v => rw [eq] at kept; exact kept
      | yield v => rw [eq] at kept; exact (ih v).trans kept
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · rfl
  · apply loop
    rintro ⟨id, other⟩ ⟨bits, kernel⟩
    dsimp only
    by_cases noBits : (bits == 0) = true <;>
      simp only [noBits, ite_true, ite_false, Bool.false_eq_true] <;>
      first | rfl |
        (by_cases wakes : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
          simp only [wakes, ite_true, ite_false, Bool.false_eq_true] <;>
          first | rfl | exact Std.TreeMap.size_modify)

theorem begin_count (k : KernelData) (tid task status pf) :
    (Exit.beginThread k tid task status pf).tasks.size = k.tasks.size := by
  unfold Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · rfl
  · have first := retarget_count k tid task (~~~task.blockedSignals)
    repeat' first | exact Eq.trans Std.TreeMap.size_modify first | split

theorem commit_count {ctx last : Context} {pid status members}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx =
      .ok (members, last)) : last.kernel.tasks.size = ctx.kernel.tasks.size := by
  have fold (k : KernelData) (threads : List (Tid × Task)) (status) :
      (threads.foldl (fun k (id, t) => Exit.beginThread k id t status false) k).tasks.size =
        k.tasks.size := by
    induction threads generalizing k with
    | nil => rfl
    | cons p tail ih => exact (ih _).trans (begin_count _ _ _ _ _)
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases p : ctx.kernel.process? pid with
  | none => rw [p] at ran; contradiction
  | some g => rw [p] at ran; cases ran; apply fold

theorem fewer_threads {k : KernelData} {pid peer t}
    (found : k.task? peer = some t) (other : t.process ≠ pid) :
    (k.threadsInOrder pid).length < k.tasks.size := by
  have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  unfold KernelData.threadsInOrder
  rw [List.length_mergeSort, ← Std.TreeMap.length_toList]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨(peer, t), mem, by simp [other]⟩

/-- With a task of another process present, a fatal signal only queues the group's exit. -/
theorem fatal_with_peer {ctx last : Context} {pid peer t status value}
    (found : ctx.kernel.task? peer = some t) (other : t.process ≠ pid)
    (ran : (Exit.fatal pid status).run ctx = .ok (value, last)) :
    ChildKept ctx.kernel last.kernel := by
  unfold Exit.fatal at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  rw [Files.check_init_exit_eq] at ran
  cases allowed : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at ran; contradiction
  | ok x =>
    cases x
    simp only [allowed, liftRequire, StateT.run_pure, pure_bind] at ran
    cases commit : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx with
    | error err => rw [commit] at ran; contradiction
    | ok pair =>
      obtain ⟨members, mid⟩ := pair
      have ⟨listed, frame⟩ := commit_group commit
      have less := fewer_threads found other
      have noFast : (members.length == mid.kernel.tasks.size) = false := by
        rw [listed, commit_count commit]; exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less)
      rw [commit] at ran
      dsimp only [bind, Except.bind] at ran
      simp only [noFast, Bool.false_and, Bool.false_eq_true, ite_false] at ran
      cases ran
      first
        | exact frame.trans (same rfl rfl rfl rfl rfl)
        | exact frame.trans (ChildKept.current _ _ (fun _ _ _ _ _ none => nomatch none))

theorem fatal_with_init {ctx last : Context} {pid status value}
    (root : ctx.kernel.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, ctx.kernel.task? pid1 = some t ∧ t.process = .namespaceInit)
    (ran : (Exit.fatal pid status).run ctx = .ok (value, last)) :
    ChildKept ctx.kernel last.kernel := by
  by_cases same : pid = .namespaceInit
  · subst pid
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
    rw [Files.check_init_exit_eq] at ran
    simp only [root] at ran
    contradiction
  · obtain ⟨task, found, process⟩ := init
    exact fatal_with_peer found (fun eq => same (eq.symm.trans process)) ran

theorem fatal_delivery {s u : KernelState} {pid status es emitted forced}
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, s.external.task? pid1 = some t ∧ t.process = .namespaceInit)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced =
      .next u emitted) : ChildKept s.external u.external := by
  let k := if forced then s.external.clearUnkillable pid else s.external
  have facts : ChildKept s.external k ∧ k.hostFacts = s.external.hostFacts ∧
      k.tasks = s.external.tasks := by
    unfold k KernelData.clearUnkillable
    repeat' first
      | exact ⟨ChildKept.same rfl rfl rfl rfl rfl, rfl, rfl⟩
      | split
  have root' : k.hostFacts.nestedPidNamespace = .known false := by rw [facts.2.1]; exact root
  have init' : ∃ t, k.task? pid1 = some t ∧ t.process = .namespaceInit := by
    simpa only [KernelData.task?, facts.2.2] using init
  rw [Files.fatal_delivery_eq] at step
  change (match runOutcome k [] (Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u emitted at step
  cases result : runOutcome k [] (Exit.fatal pid status) with
  | error stop => rw [result] at step; cases stop <;> contradiction
  | ok r =>
    rw [result] at step
    cases step
    unfold runOutcome at result
    dsimp only [bind, Except.bind] at result
    split at result <;> try contradiction
    rename_i pair executed
    obtain ⟨value, last⟩ := pair
    split at result <;> try contradiction
    cases result
    exact facts.1.trans (fatal_with_init root' init' executed)

theorem trapped_default {s u : KernelState} {p t trap failing events}
    (ref : KernelData.TaskAt s.external t)
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ task, s.external.task? pid1 = some task ∧ task.process = .namespaceInit)
    (defaulted : ∀ proc, s.external.process? ref.task.process = some proc →
      ∀ signal, Engine.forcedHandler proc ref.task signal = none)
    (step : Engine.trapped p s ref trap failing = .next u events) :
    ChildKept s.external u.external := by
  unfold Engine.trapped at step
  dsimp only [Id.run, bind, pure] at step
  split at step <;> try contradiction
  rename_i proc present
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i signal chosen
  rw [defaulted proc present signal] at step
  exact fatal_delivery root init step

/-! ## Default signal delivery -/

private theorem finish {s u : KernelState} {es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es interrupted =
      .next u out) : ChildKept s.external u.external := by
  rw [Files.finish_signal_eq] at ran
  cases interrupted with
  | none => cases ran; exact .refl _
  | some v => obtain ⟨_, _⟩ := v; cases ran; exact .refl _

private theorem finish_wake {s u : KernelState} {t es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? t).any (·.sharedSignalWake) then
        s.external.modifyTask t fun task => {task with sharedSignalWake := false} else s.external}
      es interrupted = .next u out) : ChildKept s.external u.external := by
  split at ran
  · exact (modifyTask _ _ _ (fun _ => by task_keeps)).trans (finish ran)
  · exact finish ran

private theorem dequeue {k : KernelData} {tid t info} (found : k.task? tid = some t) :
    ChildKept k (Files.dequeueSignal k tid t info) := by
  unfold Files.dequeueSignal
  split
  · exact (setTask_here _ found (by task_keeps)).trans
      (modifyTask _ _ _ (fun _ => by task_keeps))
  · exact (modifyProcess _ _ _).trans (modifyTask _ _ _ (fun _ => by task_keeps))

theorem delivery_up_to {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) :
    ChildKept s.external u.external := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    exact finish_wake ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish_wake ran
    rename_i task isTask
    split at ran <;> try exact finish_wake ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := Files.dequeueSignal s.external t task info
    obtain ⟨_, next⟩ := Files.dequeue_signal_frame (info := info) ready isTask
    have prior : ChildKept s.external k := dequeue isTask
    have retry (later : Engine.deliverSignalsUpTo p fuel {s with external := k} t es intr growth =
        .next u out) := prior.trans (ih next later)
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have isDefault : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ isProc _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores, ignored] at notIgnored
      simp only [isDefault, bne_self_eq_false, Bool.false_eq_true, ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) =
        Step.Result.next u out at ran
      by_cases protected_ : (k.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [ite_eq_left protected_] at ran
        exact retry ran
      · rw [ite_eq_right protected_] at ran
        cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        exact prior.trans (fatal_delivery (s := {s with external := k}) next.root
          (Option.map_eq_some_iff.mp next.init) ran)

theorem user_return {s u : KernelState} {tid : Tid} {es out}
    (step : Rseq.onUserReturn tid (.next s es) = .next u out) :
    ChildKept s.external u.external := by
  simp only [Rseq.onUserReturn] at step
  cases ran : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [ran] at step; cases stop <;> contradiction
  | ok k =>
    rw [ran] at step; cases step
    unfold Rseq.refreshIfNotified at ran
    split at ran
    · exact Files.refresh_relation ChildKept ChildKept.refl ChildKept.trans copy
        (fun _ _ => modifyTask _ _ _ (fun _ => by task_keeps))
        (fun _ _ => modifyTask _ _ _ (fun _ => by task_keeps)) ran
    · cases ran; exact .refl _

private theorem with_refresh {s u : KernelState} {tid out} {result : Step.Result}
    (run : Rseq.onUserReturn tid result = .next u out)
    (preserve : ∀ {v es}, result = .next v es → ChildKept s.external v.external) :
    ChildKept s.external u.external := by
  cases result with
  | next v es => exact (preserve rfl).trans (user_return run)
  | _ => cases run

/-- Signal delivery with default or ignored dispositions and a live init. -/
theorem default_delivery {p : Machine.Platform} {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals p s t es intr growth = .next u out) :
    ChildKept s.external u.external := by
  unfold Engine.deliverSignals at ran
  apply with_refresh ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch <;> first | exact delivery_up_to _ ready dispatch | exact finish dispatch
  · exact finish dispatch

/-! ## Scheduling -/

private structure Switch (k u : KernelData) : Prop where
  resources : ChildKept k u
  host : u.hostFacts = k.hostFacts
  groups : u.processes = k.processes
  thread : ∀ tid, (u.task? tid).map Task.process = (k.task? tid).map Task.process

private theorem Switch.initial (k : KernelData) : Switch k k :=
  ⟨.refl _, rfl, rfl, fun _ => rfl⟩

private theorem Switch.current {k u : KernelData} (prior : Switch k u) (current : Option Tid)
    (quiet : ∀ tid task entry, u.task? tid = some task → task.phase = .syscall entry →
      current = some tid → u.current = some tid) : Switch k {u with current} :=
  ⟨prior.resources.trans (ChildKept.current _ _ quiet), prior.host, prior.groups, prior.thread⟩

private theorem Switch.set {k u : KernelData} (prior : Switch k u) (tid : Tid) (task : Task)
    {old : Task} (same : (k.task? tid).map Task.process = some task.process)
    (found : k.task? tid = some old) (keeps : TaskKeeps old task)
    (quiet : ∀ entry, task.phase ≠ .syscall entry) : Switch k (u.setTask tid task) := by
  refine ⟨prior.resources.setTask _ found keeps quiet, prior.host, prior.groups, ?_⟩
  intro other
  rw [task?_setTask]
  split
  · subst other; exact same.symm
  · exact prior.thread _

private theorem Switch.ready {k u : KernelData} (prior : Switch k u) (old : Files.DeliveryReady k) :
    Files.DeliveryReady u := by
  refine ⟨prior.host ▸ old.root, (prior.thread _).trans old.init, ?_⟩
  intro id p got
  exact old.actions _ _ (by simpa only [KernelData.process?, prior.groups] using got)

private def switchPost (k : KernelData) : Step.Result → Prop
  | .next u _ => ChildKept k u.external
  | _ => True

private theorem deliver {k : KernelData} {s : KernelState} {p t es intr} (h : Switch k s.external)
    (old : Files.DeliveryReady k) : switchPost k (Engine.deliverSignals p s t es intr) := by
  cases run : Engine.deliverSignals p s t es intr with
  | next u out => exact h.resources.trans (default_delivery (h.ready old) run)
  | _ => trivial

private theorem kill {k : KernelData} {s : KernelState} {tid pid status} (h : Switch k s.external)
    (old : Files.DeliveryReady k) : switchPost k (match
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
      | .next u es => if (u.external.task? tid).any (·.exitWork.isSome) then
          .next {u with external.current := some tid} es else .next u es
      | x => x) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
  | next u es =>
    have ready := h.ready old
    have kept := h.resources.trans
      (fatal_delivery ready.root (Option.map_eq_some_iff.mp ready.init) ran)
    dsimp only
    split
    · rename_i exiting
      refine kept.trans (ChildKept.current _ _ ?_)
      intro other task entry found pending selected
      cases selected
      simp [found, Task.exitWork, pending] at exiting
    · exact kept
  | _ => trivial

set_option maxHeartbeats 1200000 in
private theorem schedule_post {s : KernelState} (p : Machine.Platform) (t : Tid)
    (ready : Files.DeliveryReady s.external) : switchPost s.external (Engine.schedule p s t) := by
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have lookup : s.external.task? t = some ref.task := Option.get_mem ref.present
    have target : (s.external.task? t).map Task.process = some ref.task.process := by
      rw [lookup]; rfl
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact ChildKept.refl _ | trivial
    rw [ite_eq_right current]
    by_cases busy : (ref.task.phase == .exec && ((s.external.process? ref.task.process).bind (·.groupExit)).isNone &&
      !s.external.onlyThread t ref.task.process) = true
    · rw [ite_eq_left busy]; trivial
    · rw [ite_eq_right busy]
      let finish (k : KernelData) (incoming : Option Machine.ThreadContext)
          (interrupted : Option (BitVec 64 × Syscalls.Errno)) : Step.Result := Id.run do
        let k := {k with current := some t}
        if ref.task.exitWork.isSome then return .next {s with external := k} []
        if let some status := (s.external.process? ref.task.process).bind (·.groupExit) then
          match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} ref.task.process status [] false with
          | .next next events =>
            if (next.external.task? t).any (·.exitWork.isSome) then
              return .next {next with external.current := some t} events
            return .next next events
          | result => return result
        match incoming with
        | none => return .next {s with external := k} []
        | some context => return Engine.deliverSignals p {context.installUser s with
            external := k.setTask t {ref.task with phase := .user}} t [] interrupted
      have tail (notCall : ∀ entry, ref.task.phase ≠ .syscall entry) (k : KernelData)
          (kept : Switch s.external k) (i j) : switchPost s.external (finish k i j) := by
        have selected := kept.current (some t) (by
          intro other task entry found pending chosen
          cases chosen
          obtain ⟨prev, was, keeps⟩ := kept.resources.tasks t task found
          cases Option.some.inj (lookup.symm.trans was)
          exact (notCall entry (keeps.2.2.1 entry pending)).elim)
        unfold finish
        simp only [Id.run]
        split
        · exact selected.resources
        · split
          · exact kill (s := {s with external := {k with current := some t}}) selected ready
          · cases i with
            | none => exact selected.resources
            | some c =>
              apply deliver (s := {c.installUser s with external := ({k with current := some t} : KernelData).setTask t {ref.task with phase := .user}}) _ ready
              exact selected.set t _ target lookup (by task_keeps) (by no_call)
      let outgoing (i : Option Machine.ThreadContext) (j : Option (BitVec 64 × Syscalls.Errno)) :
          Step.Result := Id.run do
        let mut kernel := s.external
        if let some current := kernel.current then
          let some task := kernel.task? current | return .reject
          match task.phase with
          | .user =>
            let outgoing := Machine.ThreadContext.capture s
            if outgoing.inShadow then return .reject
            if Machine.debugPending s then return .gap (.feature "a pending debug trap")
            if s.CPL != 3 then return .reject
            kernel := kernel.setTask current { Rseq.scheduleRefresh task with phase := .parked outgoing }
          | .starting _ _ | .exiting _ | .exec => pure ()
          | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ => return .reject
        return finish kernel i j
      have out (notCall : ∀ entry, ref.task.phase ≠ .syscall entry) (i j) :
          switchPost s.external (outgoing i j) := by
        have parked {tid task} (found : s.external.task? tid = some task) :
            Switch s.external (s.external.setTask tid {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) :=
          (Switch.initial _).set tid _ (by rw [found]; rfl) found (TaskKeeps.scheduleRefresh _ _)
            (by no_call)
        unfold outgoing
        simp only [Id.run]
        repeat' first | exact tail notCall _ (.initial _) _ _ | exact tail notCall _ (parked (by assumption)) _ _ | trivial | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out (by rw [ph]; no_call) none none
        | (rename_i ctx; exact out (by rw [ph]; no_call) (some ctx) none)
        | (rename_i entry code; exact out (by rw [ph]; no_call) (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | trivial | exact out (by rw [ph]; no_call) none none)

/-- Every accepted scheduling decision, including the signals it delivers and a group exit it
queues. -/
theorem schedule {s u : KernelState} {tid es} (ready : Files.DeliveryReady s.external)
    (step : Engine.step P s (.schedule tid) = .next u es) : ChildKept s.external u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  have post := schedule_post P tid ready
  rw [step] at post
  exact post

/-! ## Running an instruction -/

/-- An accepted run decision either satisfies the frame, or is the frame followed by the current
task's arrival at `SYSCALL`, which saves its entry. -/
theorem run (platform : Files.GeneratedPlatformFrame) {s u : KernelState} {i es}
    (process : Pid1ProcessFacts s.external) (actions : Files.defaultActions s.external)
    (step : Engine.step P s (.run i) = .next u es) :
    ChildKept s.external u.external ∨
      ∃ (tid : Tid) (mid : KernelData) (caller : Task) (entry : SyscallEntry),
        s.external.current = some tid ∧ ChildKept s.external mid ∧ mid.task? tid = some caller ∧
        u.external = mid.setTask tid {caller with phase := .syscall entry} := by
  cases curr : s.external.current with
  | none => simp [Engine.step, curr] at step
  | some tid =>
    simp only [Engine.step, curr, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => rw [user] at step; contradiction
    | some task =>
      simp only [user] at step
      cases ran : Attempt.run P s task i with
      | completed next =>
        rw [ran] at step; cases step
        exact .inl (attempt platform i task (.inl ran))
      | syscall next =>
        simp only [ran] at step
        cases callerFound : next.external.userExecution? tid with
        | none => rw [callerFound] at step; contradiction
        | some caller =>
          rw [callerFound] at step; cases step
          exact .inr ⟨tid, next.external, caller.task, _, rfl,
            attempt platform i task (.inr (.inl ran)), TaskAt.lookup caller.toTaskAt, rfl⟩
      | trap fault next =>
        simp only [ran] at step
        cases reached : next.external.taskAt? tid with
        | none => rw [reached] at step; contradiction
        | some ref =>
          rw [reached] at step
          left
          have prior := attempt platform i task (.inr (.inr ⟨_, ran⟩))
          obtain ⟨root, groups, threads⟩ :=
            Files.attempt_processes platform i task (.inr (.inr ⟨fault, ran⟩))
          apply prior.trans
          apply trapped_default ref (root.trans process.rootNamespace) _ _ step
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

end ChildKept

/-! ## What the frame gives the fields -/

theorem childExecutable_of_task {s u : KernelState} {tid : Tid} {old new : Task}
    (exe : ∀ id, (u.external.space? id).bind (·.executable) =
      (s.external.space? id).bind (·.executable))
    (found : u.external.task? tid = some new) (was : s.external.task? tid = some old)
    (space : new.space = old.space) : childExecutable u tid = childExecutable s tid := by
  simp only [childExecutable, found, was, Option.bind_some]
  rw [space]
  exact exe old.space

theorem ChildGateCalls.of_frame {s u : KernelState} (old : ChildGateCalls s)
    (frame : ChildKept s.external u.external) : ChildGateCalls u := by
  refine ⟨?_, ?_, old.init_of_task (fun new found =>
    let ⟨prev, was, space, _⟩ := frame.tasks pid1 new found
    ⟨prev, was, childExecutable_of_task frame.exe found was space⟩),
    frame.files.execs old.noExec⟩
  · intro tid child ref gate
    obtain ⟨selected, found, pending⟩ := pendingSyscall_lookup ref
    obtain ⟨prev, was, space, _, calls, _⟩ := frame.tasks tid ref.task found
    rw [childExecutable_of_task frame.exe found was space] at gate
    obtain ⟨prior, _, _, entry⟩ := pendingSyscall?_of
      (frame.called tid ref.task ref.entry found pending selected) was (calls _ pending)
    exact entry ▸ old.pending tid child prior gate
  · intro tid new entry child found waits gate
    obtain ⟨prev, was, space, _, _, keeps⟩ := frame.tasks tid new found
    rw [childExecutable_of_task frame.exe found was space] at gate
    exact old.waiting tid prev entry child was (keeps.1 entry waits) gate

/-- No task gains an rseq registration across a framed step. -/
theorem NoRseq.of_frame {s u : KernelState} (old : NoRseq s)
    (frame : ChildKept s.external u.external) : NoRseq u := by
  intro tid new found
  obtain ⟨prev, was, keeps⟩ := frame.tasks tid new found
  exact keeps.2.2.2.2 (old tid prev was)

/-- The descriptor field needs of the tasks only their address space and descriptor table, and
of the open descriptions that none is new and each keeps its target and status. -/
theorem ChildFdTables.of_tasks {s u : KernelState} (old : ChildFdTables s)
    (exe : ∀ id, (u.external.space? id).bind (·.executable) =
      (s.external.space? id).bind (·.executable))
    (tables : TablesKept s.external u.external)
    (files : FilesKept s.external u.external)
    (tasks : ∀ tid new, u.external.task? tid = some new →
      ∃ prev, s.external.task? tid = some prev ∧ new.space = prev.space ∧
        new.fileTable = prev.fileTable) : ChildFdTables u := by
  have files := files.opened
  have pipe {target : OpenTarget} (piped : ∃ id, target = .pipe id) : PlainTarget target := by
    obtain ⟨_, rfl⟩ := piped
    exact ⟨nofun, nofun, nofun⟩
  have stdio {fd} {after before : OpenFile} (status : after.status = before.status)
      (target : TargetKept before.target after.target) (held : ChildStdio fd before) :
      ChildStdio fd after := by
    have same := target.eq (pipe held.pipe)
    unfold ChildStdio; rw [status, same]; exact held
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · intro tid task init child found initFound shared
    obtain ⟨prev, was, _, table⟩ := tasks tid task found
    obtain ⟨prevInit, wasInit, _, tableInit⟩ := tasks pid1 init initFound
    exact old.own tid prev prevInit child was wasInit (by rw [← table, ← tableInit]; exact shared)
  · intro task table fd entry found tabled slot opened
    obtain ⟨prev, was, _, table'⟩ := tasks pid1 task found
    obtain ⟨after, live⟩ := Option.isSome_iff_exists.mp opened
    obtain ⟨before, prior, _⟩ := files _ _ live
    obtain ⟨origin, tabledBefore, sub⟩ := tables _ _ tabled
    exact old.parent prev origin fd entry was (table' ▸ tabledBefore) (sub fd entry slot)
      (by rw [prior]; rfl)
  · intro tid task table fd entry file child found gate tabled slot opened
    obtain ⟨prev, was, space, table'⟩ := tasks tid task found
    rw [childExecutable_of_task exe found was space] at gate
    obtain ⟨before, prior, status, target⟩ := files _ _ opened
    obtain ⟨origin, tabledBefore, sub⟩ := tables _ _ tabled
    obtain ⟨kept, copied⟩ := old.gate tid prev origin fd entry before child was gate
      (table' ▸ tabledBefore) (sub fd entry slot) prior
    refine ⟨fun keep => stdio status target (kept keep), fun closes => ?_⟩
    have copy := copied closes
    have plain : PlainTarget before.target := by
      rcases copy with ⟨_, h | ⟨_, h⟩⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, ⟨_, h⟩, _⟩ <;>
        rw [h] <;> exact ⟨nofun, nofun, nofun⟩
    exact copy.congr status (target.eq plain)
  · intro tid fd file child engine held
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
    obtain ⟨task, found, table, tabled, entry, slot, opened⟩ := held
    obtain ⟨prev, was, space, table'⟩ := tasks tid task found
    rw [childExecutable_of_task exe found was space] at engine
    obtain ⟨before, prior, status, target⟩ := files _ _ opened
    have priorHeld : descriptorFile? s tid fd = some before := by
      simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff]
      obtain ⟨origin, tabledBefore, sub⟩ := tables _ _ tabled
      exact ⟨prev, was, origin, table' ▸ tabledBefore, entry, sub fd entry slot, prior⟩
    rcases old.engine tid fd before child engine priorHeld with held | ⟨high, kinds, mode⟩
    · exact .inl (stdio status target held)
    · have plain : PlainTarget before.target := by
        rcases kinds with h | h <;> rw [h] <;> exact ⟨nofun, nofun, nofun⟩
      exact .inr ⟨high, by rw [target.eq plain]; exact kinds, by rw [status]; exact mode⟩

theorem ChildFdTables.of_frame {s u : KernelState} (old : ChildFdTables s)
    (frame : ChildKept s.external u.external) : ChildFdTables u :=
  old.of_tasks frame.exe frame.tables frame.files (fun tid new found =>
    let ⟨prev, was, keeps⟩ := frame.tasks tid new found
    ⟨prev, was, keeps.1, keeps.2.1⟩)

/-- The descriptor field across a run decision: the arrival at `SYSCALL` changes a phase only. -/
theorem ChildFdTables.of_run (platform : Files.GeneratedPlatformFrame) {s u : KernelState} {i es}
    (old : ChildFdTables s) (process : Pid1ProcessFacts s.external)
    (actions : Files.defaultActions s.external)
    (step : Engine.step P s (.run i) = .next u es) : ChildFdTables u := by
  rcases ChildKept.run platform process actions step with frame | ⟨tid, mid, caller, entry, _, frame, found, eq⟩
  · exact old.of_frame frame
  · refine old.of_tasks ?_ ?_ ?_ ?_
    · rw [eq]; exact frame.exe
    · rw [eq]; exact frame.tables
    · rw [eq]; exact frame.files
    · intro other new present
      rw [eq, task?_setTask] at present
      split at present
      · rename_i same; subst same
        cases present
        obtain ⟨prev, was, keeps⟩ := frame.tasks tid caller found
        exact ⟨prev, was, keeps.1, keeps.2.1⟩
      · obtain ⟨prev, was, keeps⟩ := frame.tasks other new present
        exact ⟨prev, was, keeps.1, keeps.2.1⟩

/-- The gate half of the call field across a run decision, given the wrapper classification of
the entry a child saves when it arrives at `SYSCALL` before its `execve`. -/
theorem ChildGateCalls.of_run (platform : Files.GeneratedPlatformFrame) {s u : KernelState} {i es}
    (old : ChildGateCalls s) (process : Pid1ProcessFacts s.external)
    (actions : Files.defaultActions s.external)
    (step : Engine.step P s (.run i) = .next u es)
    (arrival : ∀ tid task entry, tid ≠ pid1 → s.external.current = some tid →
      u.external.task? tid = some task → task.phase = .syscall entry →
      childExecutable u tid ≠ some 4 → ChildWrapperEntry entry) : ChildGateCalls u := by
  rcases ChildKept.run platform process actions step with frame | ⟨tid, mid, caller, entry, current, frame, found, eq⟩
  · exact old.of_frame frame
  · have others {other new} (ne : tid ≠ other) (present : u.external.task? other = some new) :
        mid.task? other = some new := by
      rw [eq, task?_setTask] at present
      split at present
      · rename_i same; exact (ne same).elim
      · exact present
    have initKept : ∀ task, u.external.task? pid1 = some task →
        childExecutable u pid1 = some 3 := by
      refine old.init_of_task (fun new present => ?_)
      have here := present
      rw [eq, task?_setTask] at here
      split at here
      · rename_i same
        subst same
        obtain ⟨prev, was, space, _⟩ := frame.tasks _ caller found
        cases Option.some.inj here
        refine ⟨prev, was, ?_⟩
        apply childExecutable_of_task _ present was space
        rw [eq]; exact frame.exe
      · obtain ⟨prev, was, space, _⟩ := frame.tasks pid1 new here
        refine ⟨prev, was, ?_⟩
        apply childExecutable_of_task _ present was space
        rw [eq]; exact frame.exe
    refine ⟨?_, ?_, initKept, by rw [eq]; exact frame.files.execs old.noExec⟩
    · intro other child ref gate
      obtain ⟨selected, present, pending⟩ := pendingSyscall_lookup ref
      by_cases same : tid = other
      · subst same
        exact arrival tid ref.task ref.entry child current present pending gate
      · have was := frame.called other ref.task ref.entry (others same present) pending
          (by rw [eq] at selected; exact selected)
        exact (same (Option.some.inj (current.symm.trans was))).elim
    · intro other new saved child present waits gate
      by_cases same : tid = other
      · subst same
        have lookup : u.external.task? tid = some {caller with phase := .syscall entry} := by
          rw [eq, task?_setTask]
          split
          · rfl
          · rename_i ne; exact (ne rfl).elim
        cases Option.some.inj (lookup.symm.trans present)
        rcases waits with ⟨_, waits⟩ | ⟨_, waits⟩ <;> exact Task.Phase.noConfusion waits
      · obtain ⟨prev, was, space, _, _, keeps⟩ := frame.tasks other new (others same present)
        have exe : childExecutable u other = childExecutable s other := by
          apply childExecutable_of_task _ present was space
          rw [eq]; exact frame.exe
        rw [exe] at gate
        exact old.waiting other prev saved child was (keeps.1 saved waits) gate

/-- No rseq registration appears across a run decision: the arrival at `SYSCALL` changes a phase
only. -/
theorem NoRseq.of_run (platform : Files.GeneratedPlatformFrame) {s u : KernelState} {i es}
    (old : NoRseq s) (process : Pid1ProcessFacts s.external)
    (actions : Files.defaultActions s.external)
    (step : Engine.step P s (.run i) = .next u es) : NoRseq u := by
  rcases ChildKept.run platform process actions step with frame | ⟨tid, mid, caller, entry, _, frame, found, eq⟩
  · exact old.of_frame frame
  · intro other new present
    rw [eq, task?_setTask] at present
    split at present
    · rename_i same; subst same
      cases present
      obtain ⟨prev, was, keeps⟩ := frame.tasks tid caller found
      exact keeps.2.2.2.2 (old tid prev was)
    · obtain ⟨prev, was, keeps⟩ := frame.tasks other new present
      exact keeps.2.2.2.2 (old other prev was)

/-! ## Premises of the reply cases, stated for their suppliers -/

/-- For the `parent` conjunct of `ChildFds` (coverage, call-site registers): PID 1 issues `open`
and `pipe2` with `O_CLOEXEC`. `socket`'s `SOCK_CLOEXEC` is `Coverage.Pid1CallRegisters.socket`. -/
def Pid1OpenFlagsCloexec (s : KernelState) : Prop :=
  ∀ ref : KernelData.PendingSyscall s.external pid1,
    (Engine.syscallNumber ref.entry.context = Syscalls.Files.Open.number ∨
        Engine.syscallNumber ref.entry.context = Syscalls.Pipe.pipe2Number) →
      (Engine.syscallArguments ref.entry.context).arg2.setWidth 32 &&&
        Syscalls.Files.OpenFlags.O_CLOEXEC ≠ 0

/-- For the `dup2` reply case of `ChildFds.gate`: the description a child's pending `dup2` copies
is the pipe end its target descriptor must hold. It follows from `ForkPipeStatuses`
(slots 2 and 5 at PID 1's fork site), the copies the child keeps of those two slots, and the
registers of the child's three `dup2` calls. -/
def ChildDup2Sources (s : KernelState) : Prop :=
  ∀ tid, tid ≠ pid1 → ∀ ref : KernelData.PendingSyscall s.external tid,
    childExecutable s tid ≠ some 4 →
    Engine.syscallNumber ref.entry.context = Syscalls.Files.Dup2.number →
    ∀ file,
      descriptorFile? s tid
        ((Engine.syscallArguments ref.entry.context).arg1.setWidth 32).toNat = some file →
      ChildStdio ((Engine.syscallArguments ref.entry.context).arg2.setWidth 32).toNat file

end ProvableZdr.Gate.Proof
