import ProvableZdr.Gate.Proof.Machine.ChildExec

/-! # `execve`: the part before the point of no return

Up to the call of `Execve.complete`, `Execve.execute` only reads: it copies the path and the
argument strings, resolves and checks the executable, and takes the loader's choices from the
reply. Its one write requests an rseq refresh on the caller. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace Execs
open Walk

theorem reads_liftRequire {α : Type} (x : Except MissingFact α) : Reads (liftRequire x) := by
  cases x with
  | ok v => exact Reads.ret v
  | error fact => exact Reads.stop _

theorem reads_map {α β : Type} {op : SysM α} (f : α → β) (reads : Reads op) : Reads (f <$> op) := by
  intro ctx last value ran
  rw [StateT.run_map] at ran
  cases inner : op.run ctx with
  | error stop => rw [inner] at ran; cases ran
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [inner] at ran
    cases ran
    exact reads inner

theorem reads_checkUserString (address length : Nat) : Reads (checkUserString address length) := by
  unfold checkUserString checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first
    | with_reducible apply Reads.succeeds
    | (rintro _ _ _ ⟨⟩; rfl)
    | reads_step

theorem reads_storageError : Reads Files.StatResult.readLookupStorageError? := by
  unfold Files.StatResult.readLookupStorageError?
  repeat' first
    | with_reducible exact Reads.peekError
    | reads_step

theorem reads_reply (result : Files.StatResult.LookupResult) : Reads result.reply := by
  cases result <;> simp only [Files.StatResult.LookupResult.reply] <;>
    repeat' first
      | with_reducible exact reads_storageError
      | reads_step

/-! ### Copies in `ExceptT Errno SysM` -/

/-- A copy step that only reads the kernel. -/
def CopyReads {α : Type} (x : ExceptT Errno SysM α) : Prop := Reads x.run

namespace CopyReads

theorem bind {α β : Type} {x : ExceptT Errno SysM α} {f : α → ExceptT Errno SysM β}
    (first : CopyReads x) (rest : ∀ a, CopyReads (f a)) : CopyReads (x >>= f) := by
  unfold CopyReads at *
  rw [ExceptT.run_bind]
  refine Reads.bind first (fun r => ?_)
  cases r with
  | ok a => exact rest a
  | error e => exact Reads.ret _

theorem ret {α : Type} (a : α) : CopyReads (pure a : ExceptT Errno SysM α) := by
  unfold CopyReads
  exact Reads.ret _

theorem fail {α : Type} (e : Errno) : CopyReads (throw e : ExceptT Errno SysM α) := by
  unfold CopyReads
  exact Reads.ret _

theorem lift {α : Type} {op : SysM α} (reads : Reads op) :
    CopyReads (liftM op : ExceptT Errno SysM α) := by
  unfold CopyReads
  exact reads_map Except.ok reads

theorem mk {α : Type} {op : SysM (Except Errno α)} (reads : Reads op) :
    CopyReads (ExceptT.mk op) := reads

theorem branch {α : Type} (c : Prop) [Decidable c] (yes no : ExceptT Errno SysM α)
    (left : CopyReads yes) (right : CopyReads no) : CopyReads (if c then yes else no) := by
  split <;> assumption

theorem loop {α β : Type} (items : List α) (init : β)
    (f : α → β → ExceptT Errno SysM (ForInStep β)) (each : ∀ x b, CopyReads (f x b)) :
    CopyReads (forIn items init f) := by
  induction items generalizing init with
  | nil => simp only [List.forIn_nil]; exact ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind (each x init) (fun step => ?_)
    cases step with
    | done b => exact ret b
    | yield b => exact ih b

end CopyReads

theorem reads_getFsContext : Reads getFsContext := by
  unfold getFsContext
  repeat' reads_step

/-- One structural step of a copy walk. -/
macro "copy_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply CopyReads.ret
  | with_reducible apply CopyReads.fail
  | with_reducible exact CopyReads.lift (Walk.Reads.access ..)
  | with_reducible exact CopyReads.lift Walk.Reads.space
  | with_reducible exact CopyReads.lift Walk.Reads.getState
  | with_reducible exact CopyReads.lift Walk.Reads.task
  | with_reducible exact CopyReads.lift reads_getFsContext
  | with_reducible exact CopyReads.lift (reads_checkUserString ..)
  | with_reducible exact CopyReads.lift (reads_allocationFailed _)
  | with_reducible exact CopyReads.lift (Walk.Reads.stop _)
  | with_reducible exact CopyReads.mk (reads_reply _)
  | with_reducible apply CopyReads.branch
  | with_reducible refine CopyReads.bind ?_ (fun _ => ?_)
  | split)

theorem copy_strings (pointers : List Nat) (budget used : Nat) (mayFail : Nat → Bool) :
    CopyReads ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.strings)
      pointers budget used mayFail) :=
  fun {_ _ _} ran => LinuxLemmas.Execve.except_strings pointers budget used mayFail ran

theorem copy_input (path : List UInt8) (argv envp stackLimit : Nat) (mayFail : Nat → Bool) :
    CopyReads ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.input)
      path argv envp stackLimit mayFail) :=
  fun {_ _ _} ran => LinuxLemmas.Execve.except_input path argv envp stackLimit mayFail ran

/-- The open of the executable (`none`) or of its interpreter (`some chosen`). -/
theorem reads_openExecutable (path : List UInt8) (interpreter : Option (Option Errno)) :
    Reads (ExceptT.run
      ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.openExecutable)
        path interpreter)) :=
  fun {_ _ _} ran => LinuxLemmas.Execve.reads_openExecutable path interpreter ran

theorem reads_input (path : List UInt8) (argv envp stackLimit : Nat) (mayFail : Nat → Bool) :
    Reads (ExceptT.run
      ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.input)
        path argv envp stackLimit mayFail)) :=
  copy_input path argv envp stackLimit mayFail

/-! ### The walk of `Execve.execute` -/

/-- From any state whose kernel satisfies `S`, a successful run of `op` ends in `T`. -/
def Outcomes (S : KernelData → Prop) (T : Outcome → KernelData → Prop) (op : SysM Outcome) :
    Prop :=
  ∀ {ctx last out}, S ctx.kernel → op.run ctx = .ok (out, last) → T out last.kernel

namespace Outcomes

theorem reads_bind {S T} {α : Type} {a : SysM α} {f : α → SysM Outcome} (reads : Reads a)
    (rest : ∀ v, Outcomes S T (f v)) : Outcomes S T (a >>= f) := by
  intro ctx last out held ran
  obtain ⟨v, mid, first, tail⟩ := run_bind_ok ran
  exact rest v (by rw [reads first]; exact held) tail

theorem ret {S T} {out : Outcome} (good : ∀ g, S g → T out g) : Outcomes S T (pure out) := by
  rintro ctx _ _ held ⟨⟩
  exact good ctx.kernel held

theorem stop {S T} (err : Stop) : Outcomes S T (throw err) := by
  rintro _ _ _ _ ⟨⟩

end Outcomes

namespace Outcomes

theorem stop_bind {S T} {α : Type} (err : Stop) (f : α → SysM Outcome) :
    Outcomes S T ((throw err : SysM α) >>= f) := by
  intro ctx last out _ ran
  obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
  cases bad

end Outcomes

namespace Outcomes

/-- `execve` by a caller alone in its group, for any program (`LinuxLemmas.Execve.execute_walk`): a
return before the path is copied leaves `k` (`ret0`); one after the RLIMIT_NPROC flag is cleared,
which happens only when it was `.possible`, leaves the cleared row (`retL`); one after the rseq
refresh leaves the refreshed row (`ret1`), where `Execve.complete` starts (`leaf`). -/
theorem execute {k : KernelData} {tid : Tid} {task : Task} {T : Outcome → KernelData → Prop}
    {raw : RawArguments} (current : k.current = some tid) (found : k.task? tid = some task)
    (alone : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true)
    (ret0 : ∀ value g, g = k → T (.returns value) g)
    (retL : task.credentials.processLimitFlag = .possible → ∀ value g,
      g = k.setTask tid (LinuxLemmas.Execve.limitCleared task) → T (.returns value) g)
    (ret1 : ∀ value g, g = k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) →
      T (.returns value) g)
    (leaf : ∀ work, Outcomes
      (fun g => g = k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) T
      (Execve.complete work)) :
    Outcomes (fun g => g = k) T (Execve.execute raw) := by
  intro ctx last out held ran
  exact LinuxLemmas.Execve.execute_walk (T := T) current found alone (fun value => ret0 value _ rfl)
    (fun possible value => retL possible value _ rfl) (fun value => ret1 value _ rfl)
    (fun work {_ _ _} held' ran' => leaf work held' ran') held ran

end Outcomes

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- An installed exec keeps PID 1's saved context: PID 1's task and the selection are untouched
after the caller's cleanup. -/
theorem Installed.kept {k u : KernelData} {tid : Tid} {task : Task}
    (installed : Installed k u tid task) (child : tid ≠ pid1) : Coverage.Kept k u := by
  obtain ⟨mid, built, cur, fresh, files, table, group, departs, _, _, _, inv, tasksEq, _, _, _, _,
    _, currentEq, _⟩ := installed.shape
  refine departs.kept.trans ⟨.of_lookup ?_, fun selected => ?_⟩
  · simp only [KernelData.task?, inv.tasks, tasksEq, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert, tid_compare_eq]
    rw [if_neg child]
  · rw [inv.current, currentEq] at selected
    exact selected

/-- Installing the new image can retain or release existing open descriptions. -/
theorem Installed.files {k u : KernelData} {tid : Tid} {task : Task}
    (installed : Installed k u tid task) : FilesKept k u := by
  obtain ⟨mid, built, _, _, _, _, _, departs, _, _, _, released, _, _, _,
    ⟨_, _, _, execs⟩, files, _⟩ := installed.shape
  exact departs.files.trans ((FilesKept.of_eq files (fun empty => execs ▸ empty)).trans released.files)

/-- Every task in the kernel has an empty seccomp filter chain. -/
def EmptyFilters (k : KernelData) : Prop :=
  ∀ tid task, k.task? tid = some task → task.seccompFilters = []

theorem filters_of_rows {k u : KernelData} (rows : HandlerTasks k u) (empty : EmptyFilters k) :
    EmptyFilters u := by
  intro tid t found
  obtain ⟨prior, was, filters, _⟩ := rows tid t found
  exact filters.trans (empty tid prior was)

theorem Installed.filters {k u : KernelData} {tid : Tid} {task : Task}
    (installed : Installed k u tid task) (empty : EmptyFilters k) : EmptyFilters u := by
  obtain ⟨mid, built, cur, fresh, _, _, _, departs, found, _, _, released, tasks, _, _, _, _,
    _, _, _, _, filters, _⟩ := installed.shape
  have before := filters_of_rows departs.taskRows empty
  intro q t hit
  simp only [KernelData.task?, released.tasks, tasks, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert, tid_compare_eq] at hit
  split at hit
  · cases hit
    exact filters.trans (before _ _ found)
  · exact before q t hit

/-- What `execute_files_filters` gives each accepted exit. -/
abbrev FilesPost (s : KernelState) (pre k0 : KernelData) (out : Outcome) (g : KernelData) : Prop :=
  (Fields s g ∧ Coverage.Kept s.external g ∧ FilesKept pre g ∧ (EmptyFilters k0 → EmptyFilters g)) ∧
    ∀ context fp, out ≠ .restores context fp

set_option maxHeartbeats 3200000 in
/-- `execve` by the lone gate child, from the kernel `k0` the handler starts in: every accepted
exit leaves the fields and keeps PID 1's saved context, and none restores a signal frame. -/
theorem execute_files_filters {s : KernelState} {k0 pre : KernelData} {tid : Tid} {task init : Task}
    {raw : RawArguments} (start : Fields s k0) (kept0 : Coverage.Kept s.external k0)
    (files0 : FilesKept pre k0) (sockets : OnlyVsockSockets k0) (current : k0.current = some tid)
    (found : k0.task? tid = some task) (child : tid ≠ pid1)
    (leader : task.process.leaderTid = tid)
    (only : ∀ other t, k0.task? other = some t → other = tid ∨ other = pid1)
    (alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid)
    (initFound : k0.task? pid1 = some init) (apart : init.process ≠ task.process)
    (holds : init.holdsResources = true) (differs : init.fileTable ≠ task.fileTable)
    (initTable : (k0.fileTable? init.fileTable).isSome = true)
    (gateClass : childExecutable { s with external := k0 } tid ≠ some 4) :
    Outcomes (fun g => g = k0)
      (fun out g => (Fields s g ∧ Coverage.Kept s.external g ∧ FilesKept pre g ∧ (EmptyFilters k0 → EmptyFilters g)) ∧
        ∀ context fp, out ≠ .restores context fp)
      (Execve.execute raw) := by
  have notFork : NotFork k0 := fun _ _ selected =>
    (child (Option.some.inj (current.symm.trans selected))).elim
  -- `execve` rewrites the caller's row only in its RLIMIT_NPROC flag and its rseq refresh request.
  have clearedRow : ∀ value, FilesPost s pre k0 (.returns value)
      (k0.setTask tid (LinuxLemmas.Execve.limitCleared task)) := by
    have handled : Handled k0 (k0.setTask tid (LinuxLemmas.Execve.limitCleared task)) :=
      Handled.setCurrent current found rfl rfl rfl (fun _ pending => pending)
        (fun _ waits => .inl waits) (saved := fun _ _ => Coverage.PhaseKept.refl _)
    intro value
    exact ⟨⟨start.handled handled, kept0.trans (handled.kept notFork),
      files0.trans handled.replied.files, filters_of_rows handled.tasks⟩, fun _ _ => nofun⟩
  have refreshedRow : ∀ value, FilesPost s pre k0 (.returns value)
      (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) := by
    have handled : Handled k0
        (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
      Handled.setCurrent current found rfl rfl rfl (fun _ pending => pending)
        (fun _ waits => .inl waits) (saved := fun _ _ => Coverage.PhaseKept.refl _)
    intro value
    exact ⟨⟨start.handled handled, kept0.trans (handled.kept notFork),
      files0.trans handled.replied.files, filters_of_rows handled.tasks⟩, fun _ _ => nofun⟩
  have leaf : ∀ work, LinuxLemmas.Execve.Outcomes
      (· = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (FilesPost s pre k0) (Execve.complete work) := by
    intro work ctx last out at1 ran
    have handled : Handled k0 (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
      Handled.setCurrent current found rfl rfl rfl (fun _ pending => pending)
        (fun _ waits => .inl waits) (saved := fun _ _ => Coverage.PhaseKept.refl _)
    have fields1 : Fields s (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) := start.handled handled
    have kept1 : Coverage.Kept s.external (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
      kept0.trans (handled.kept notFork)
    have files1 := files0.trans handled.replied.files
    have filter1 := filters_of_rows handled.tasks
    have eq1 : ctx.kernel = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := at1
    have found1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      rw [task?_setTask, if_pos rfl]
    have elsewhere (other : Tid) (ne : other ≠ tid) :
        (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? other = k0.task? other := by
      rw [task?_setTask, if_neg (fun eq => ne eq.symm)]
    have only1 : ∀ other t, (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? other = some t →
        other = tid ∨ other = pid1 := by
      intro other t got
      by_cases same : other = tid
      · exact .inl same
      · exact only other t (elsewhere other same ▸ got)
    have initFound1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? pid1 = some init := by
      rw [elsewhere pid1 (Ne.symm child)]
      exact initFound
    rcases complete_run (ctx := ctx) (task := (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) (init := init)
        (by rw [eq1]; exact fun id sock got => sockets id sock got) (by rw [eq1]; exact current)
        (by rw [eq1]; exact found1) child leader (by rw [eq1]; exact only1)
        (by rw [eq1]; exact initFound1) apart holds differs ran with
      ⟨departs, exits⟩ | ⟨installed, ip, sp, executes⟩
    · rw [eq1] at departs
      refine ⟨⟨⟨fields1.gate.of_departs
          (s := { s with external := k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) })
          (u := { s with external := last.kernel })
          (fun other got => by
            obtain rfl := Option.some.inj (initFound1.symm.trans got)
            exact initTable) departs,
        fields1.fds.of_departs
          (s := { s with external := k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) })
          (u := { s with external := last.kernel }) departs,
        fields1.rseq.of_departs
          (s := { s with external := k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) })
          (u := { s with external := last.kernel }) departs,
        departs.ready fields1.ready⟩, kept1.trans departs.kept, files1.trans departs.files,
          fun empty => filters_of_rows departs.taskRows (filter1 empty)⟩, ?_⟩
      rw [exits]
      exact fun _ _ => nofun
    · rw [eq1] at installed
      refine ⟨⟨fields fields1 installed child found1 ?_ only1 initFound1 holds initTable,
        kept1.trans (installed.kept child), files1.trans installed.files,
          fun empty => installed.filters (filter1 empty)⟩, ?_⟩
      · intro bad
        apply gateClass
        simp only [childExecutable, found1, found, Option.bind_some] at bad ⊢
        exact bad
      · rw [executes]
        exact fun _ _ => nofun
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
  intro ctx last out initial ran
  exact LinuxLemmas.Execve.execute_walk (T := FilesPost s pre k0) current found peersEmpty
    (fun _ => ⟨⟨start, kept0, files0, fun empty => empty⟩, fun _ _ => nofun⟩)
    (fun _ => clearedRow) refreshedRow leaf initial ran

end Execs

end ProvableZdr.Gate.Proof
