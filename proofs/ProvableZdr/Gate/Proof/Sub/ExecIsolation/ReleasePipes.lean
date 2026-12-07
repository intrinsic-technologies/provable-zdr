import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorEntry
import ProvableZdr.Gate.Proof.Machine.Quiet.FileRelease
import LinuxUserProofs.VM.Close

/-!
# Pipes across the release of a departed task's resources

A release of an open description erases the description, wakes epoll instances and drops the pipes
that no description names (`KernelData.dropUnopenedPipes`). It moves no bytes. So across
`KernelData.releaseDeparted`:

* a pipe is as it was or it is gone, and it is as it was while a description still names it;
* a pipe description that is left is a description that was there, unchanged;
* a pipe description that a descriptor of another table holds stays.

`release_pipes` states this for a table `owner` other than the departed task's.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- An epoll update leaves a pipe description as it is. -/
theorem mapEpolls_pipe (table : OpenFileTable) (g : Epoll.State → Epoll.State) {id : OpenFileId}
    {f : OpenFile} {pipe : PipeId} (target : f.target = .pipe pipe) :
    (table.mapEpolls g).openFiles.get? id = some f ↔ table.openFiles.get? id = some f := by
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  cases row : table.openFiles[id]? with
  | none => simp
  | some opened =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro eq
      split at eq
      · subst eq
        cases target
      all_goals exact eq
    · intro eq
      subst eq
      simp [target, OpenTarget.testEpoll]

/-- Erasing a description leaves the other pipe descriptions as they are. -/
theorem erase_pipe (table : OpenFileTable) (closing : OpenFileId) {id : OpenFileId}
    {f : OpenFile} {pipe : PipeId} (target : f.target = .pipe pipe) :
    (table.erase closing).openFiles.get? id = some f ↔
      closing ≠ id ∧ table.openFiles.get? id = some f := by
  unfold OpenFileTable.erase
  rw [mapEpolls_pipe _ _ target]
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
  by_cases same : closing = id
  · subst same
    simp [Std.ReflCmp.compare_self]
  · have cmp : compare closing id ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
    simp [cmp, same]

/-- What dropping the unnamed pipes does to one pipe. -/
theorem drop_pipe (k : KernelData) (pipe : PipeId) :
    (k.dropUnopenedPipes.pipes.get? pipe = k.pipes.get? pipe ∨
      k.dropUnopenedPipes.pipes.get? pipe = none) ∧
    ∀ id f, k.openFiles.openFiles.get? id = some f → f.target = .pipe pipe →
      k.dropUnopenedPipes.pipes.get? pipe = k.pipes.get? pipe := by
  simp only [KernelData.dropUnopenedPipes, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_filter']
  cases row : k.pipes[pipe]? with
  | none => exact ⟨.inl rfl, fun _ _ _ _ => rfl⟩
  | some p =>
    simp only [Option.filter_some]
    refine ⟨by split <;> simp, ?_⟩
    intro id f found target
    have referenced : k.openFiles.openFiles.toList.any (fun row => match row.2.target.testPipe with
        | .is other => other == pipe | .isNot | .unknown => false) = true :=
      List.any_eq_true.mpr ⟨(id, f), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,
        by simp [target, OpenTarget.testPipe]⟩
    split
    · rfl
    · rename_i missing
      exact (missing (Bool.or_eq_true_iff.mpr (.inr referenced))).elim

/-- What one release keeps of pipes and pipe descriptions. -/
structure PipeStep (k u : KernelData) : Prop where
  tables : u.fileTables = k.fileTables
  back : ∀ {id f pipe}, u.openFiles.openFiles.get? id = some f → f.target = .pipe pipe →
    k.openFiles.openFiles.get? id = some f
  live : ∀ {id f pipe}, u.openFiles.openFiles.get? id = some f → f.target = .pipe pipe →
    u.pipes.get? pipe = k.pipes.get? pipe
  queues : ∀ pipe, u.pipes.get? pipe = k.pipes.get? pipe ∨ u.pipes.get? pipe = none
  held : ∀ {id f pipe}, k.openFiles.openFiles.get? id = some f → f.target = .pipe pipe →
    k.openFileHeld id = true → u.openFiles.openFiles.get? id = some f

theorem PipeStep.refl (k : KernelData) : PipeStep k k :=
  ⟨rfl, fun found _ => found, fun _ _ => rfl, fun _ => .inl rfl, fun found _ _ => found⟩

/-- The resources of an unheld description. -/
theorem released_pipes {k : KernelData} (free : VM.NoKvm k) {closing : OpenFileId}
    (unused : k.openFileHeld closing = false) :
    PipeStep k (VM.releasedFileResources k closing) := by
  have shape : ∃ raw : KernelData, VM.releasedFileResources k closing = raw.dropUnopenedPipes ∧
      raw.pipes = k.pipes ∧ raw.fileTables = k.fileTables ∧
      ∀ {id f pipe}, f.target = .pipe pipe →
        (raw.openFiles.openFiles.get? id = some f ↔
          closing ≠ id ∧ k.openFiles.openFiles.get? id = some f) := by
    simp only [VM.releasedFileResources, VM.releaseDriver_noKvm free closing]
    repeat' split
    all_goals first
      | exact ⟨_, rfl, rfl, rfl, fun target => erase_pipe _ _ target⟩
      | exact ⟨_, rfl, rfl, rfl, fun target =>
          (mapEpolls_pipe _ _ target).trans ((mapEpolls_pipe _ _ target).trans (erase_pipe _ _ target))⟩
  obtain ⟨raw, eq, pipes, tables, rows⟩ := shape
  rw [eq]
  refine ⟨tables, ?_, ?_, ?_, ?_⟩
  · intro id f pipe found target
    exact ((rows target).mp found).2
  · intro id f pipe found target
    exact ((drop_pipe raw pipe).2 id f found target).trans (congrArg (·.get? pipe) pipes)
  · intro pipe
    rcases (drop_pipe raw pipe).1 with same | gone
    · exact .inl (same.trans (congrArg (·.get? pipe) pipes))
    · exact .inr gone
  · intro id f pipe found target held
    exact (rows target).mpr ⟨fun eq => Bool.noConfusion (unused.symm.trans (eq ▸ held)), found⟩

/-- One release, as the pure function of the new pin. -/
theorem release_pipe_pure {k : KernelData} (closing : OpenFileId) (free : VM.NoKvm k) :
    PipeStep k (k.releaseOpenFile closing) := by
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact .refl k
  · rename_i unused
    have step := released_pipes free (closing := closing) (by simpa using unused)
    split
    · exact ⟨step.tables, step.back, step.live, step.queues, step.held⟩
    all_goals exact step

/-- One release. -/
theorem release_pipe_step {k u : KernelData} {closing es} (free : VM.NoKvm k)
    (_sockets : OnlyVsockSockets k) (ran : k.releaseOpenFileE closing = .ok (u, es)) :
    PipeStep k u := by
  obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok ran
  exact release_pipe_pure closing free

theorem release_checked_pipe_step {k u : KernelData} {closing es} (free : VM.NoKvm k)
    (sockets : OnlyVsockSockets k) (ran : k.releaseOpenFileCheckedE closing = .ok (u, es)) :
    PipeStep k u := by
  rw [KernelData.releaseOpenFileCheckedE_eq] at ran
  split at ran <;> first | contradiction | exact release_pipe_step free sockets ran

/-- What the release of a departed task has kept of the pipes of `k`, for the descriptor table
`owner` of another task: the table is as it was, and so is each pipe description it holds. -/
structure PipesKept (k : KernelData) (owner : FileTableId) (table : FileTable) (g : KernelData) :
    Prop where
  free : VM.NoKvm g
  sockets : OnlyVsockSockets g
  row : g.fileTable? owner = some table
  back : ∀ {id f pipe}, g.openFiles.openFiles.get? id = some f → f.target = .pipe pipe →
    k.openFiles.openFiles.get? id = some f
  live : ∀ {id f pipe}, g.openFiles.openFiles.get? id = some f → f.target = .pipe pipe →
    g.pipes.get? pipe = k.pipes.get? pipe
  queues : ∀ pipe, g.pipes.get? pipe = k.pipes.get? pipe ∨ g.pipes.get? pipe = none
  held : ∀ {fd e f pipe}, table.descriptors.get? fd = some e →
    k.openFiles.openFiles.get? e.openFileId = some f → f.target = .pipe pipe →
    g.openFiles.openFiles.get? e.openFileId = some f

/-- A change that keeps the descriptions, the pipes and the row of `owner`. -/
theorem PipesKept.same {k g n : KernelData} {owner table} (old : PipesKept k owner table g)
    (free : VM.NoKvm n) (sockets : OnlyVsockSockets n) (row : n.fileTable? owner = some table)
    (files : n.openFiles = g.openFiles) (pipes : n.pipes = g.pipes) : PipesKept k owner table n where
  free := free
  sockets := sockets
  row := row
  back := fun found target => old.back (by rw [← files]; exact found) target
  live := fun found target => by
    rw [pipes]
    exact old.live (by rw [← files]; exact found) target
  queues := fun pipe => by
    rw [pipes]
    exact old.queues pipe
  held := fun slot found target => by
    rw [files]
    exact old.held slot found target

/-- One release. -/
theorem PipesKept.step {k g u : KernelData} {owner table} (old : PipesKept k owner table g)
    (step : PipeStep g u) (free : VM.NoKvm u) (sockets : OnlyVsockSockets u) :
    PipesKept k owner table u where
  free := free
  sockets := sockets
  row := by simpa only [KernelData.fileTable?, step.tables] using old.row
  back := fun found target => old.back (step.back found target) target
  live := fun found target =>
    (step.live found target).trans (old.live (step.back found target) target)
  queues := fun pipe => by
    rcases step.queues pipe with same | gone
    · rcases old.queues pipe with was | none
      · exact .inl (same.trans was)
      · exact .inr (same.trans none)
    · exact .inr gone
  held := fun slot found target =>
    step.held (old.held slot found target) target
      (TwoProcessFrame.held_of_descriptor g old.row slot)

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- The release of a departed task's resources, seen from the descriptor table `owner` of another
task. -/
theorem release_pipes {k u : KernelData} {task : Task} {es : List Event} {owner : FileTableId}
    {table : FileTable} (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (row : k.fileTable? owner = some table) (other : owner ≠ task.fileTable)
    (ran : k.releaseDepartedE [task] = .ok (u, es)) : PipesKept k owner table u := by
  have apart : compare task.fileTable owner ≠ .eq :=
    fun eq => other (Std.LawfulEqCmp.eq_of_compare eq).symm
  have checked : ∀ {g : KernelData} fd, PipesKept k owner table g →
      Released.Holds (PipesKept k owner table) (g.releaseOpenFileCheckedE fd) := by
    rintro g fd h ⟨next, events⟩ one
    have kept := KernelFrame.release_checked_storage h.free h.sockets one
    exact h.step (release_checked_pipe_step h.free h.sockets one) kept.free kept.sockets
  have start : PipesKept k owner table k :=
    ⟨free, sockets, row, fun found _ => found, fun _ _ => rfl, fun _ => .inl rfl,
      fun _ found _ => found⟩
  refine KernelFrame.release_table_fold (A := PipesKept k owner table)
    (B := PipesKept k owner table) ⟨?_, checked⟩ ⟨checked, ?_, ?_⟩ start ?_ ran
  · intro g h f
    refine h.same ⟨h.free.files, h.free.vms⟩ h.sockets ?_ rfl rfl
    have := h.row
    simp only [KernelData.fileTable?, KernelData.modifyFileTable, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_modify] at this ⊢
    rw [ite_eq_right apart]
    exact this
  · rintro g fd h ⟨next, events⟩ one
    have kept := KernelFrame.release_file_storage h.free h.sockets one
    exact h.step (release_pipe_step h.free h.sockets one) kept.free kept.sockets
  · intro g h time last eq
    rcases eq with rfl | rfl
    · exact h.same ⟨h.free.files, h.free.vms⟩ h.sockets h.row rfl rfl
    · exact h.same ⟨h.free.files, h.free.vms⟩ h.sockets h.row rfl rfl
  · intro g h sp ft fs _ tables _ _
    refine h.same ⟨h.free.files, h.free.vms⟩ h.sockets ?_ rfl rfl
    rcases tables with rfl | ⟨rfl, _⟩
    · exact h.row
    · have := h.row
      simp only [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_erase] at this ⊢
      rw [ite_eq_right apart]
      exact this

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
