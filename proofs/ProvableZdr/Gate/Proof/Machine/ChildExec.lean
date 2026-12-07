import ProvableZdr.Gate.Proof.Machine.ChildOpen
import ProvableZdr.Gate.LinuxLemmas.Execve
import ProvableZdr.Gate.LinuxLemmas.Close

/-! # `execve` and the child fields

`Execve.complete` is the committed half of `execve`: the caller takes its group's leader TID,
cleans up its robust list and clear-child-TID word, and then either dies (a loader failure past
the point of no return) or receives a new address space and a new descriptor table without its
close-on-exec descriptors, after which its old resources are released. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Replacing a task other than PID 1 by one the exit code may leave. -/
theorem Departs.setTask {k : KernelData} {tid : Tid} {old : Task} (new : Task)
    (found : k.task? tid = some old) (keeps : ExitKeeps old new) (child : tid ≠ pid1)
    (filters : new.seccompFilters = old.seccompFilters := by rfl)
    (user : new.phase = .user → old.phase = .user := by exact id)
    (fault : new.signalFault = old.signalFault := by rfl) :
    Departs k (k.setTask tid new) := by
  refine ⟨?_, ?_, .refl _, .refl _, rfl, fun _ g got => ⟨g, got, rfl, rfl⟩, ⟨.of_lookup ?_, id⟩,
    .setTask found (Prod.ext filters fault) user⟩
  · intro other task got
    rw [task?_setTask] at got
    split at got
    · rename_i same
      subst same
      obtain rfl : new = task := Option.some.inj got
      obtain ⟨space, table, group, calls, waits, rseq, exits⟩ := keeps
      exact ⟨old, found, space, table, group, fun entry pending => ⟨calls entry pending, id⟩, waits,
        rseq, exits, .inl (by rw [space]; rfl)⟩
    · exact ⟨task, got, rfl, rfl, rfl, fun _ pending => ⟨pending, id⟩, fun _ waits => waits, id,
        fun work exiting => ⟨work, exiting⟩, .inl rfl⟩
  · intro init initFound
    refine ⟨init, ?_, rfl, rfl, id, id⟩
    rw [task?_setTask, if_neg child]
    exact initFound
  · rw [task?_setTask, if_neg child]

/-- A fatal signal for a group other than that of some present task only queues the group's exit
(as `ChildKept.fatal_with_peer`, for the exit frame). -/
theorem Departs.fatal {ctx last : Context} {pid : ProcessId} {peer : Tid} {t : Task}
    {status : ExitStatus} {value : Outcome}
    (found : ctx.kernel.task? peer = some t) (other : t.process ≠ pid)
    (ran : (Exit.fatal pid status).run ctx = .ok (value, last)) :
    Departs ctx.kernel last.kernel ∧ value = .exits := by
  unfold Exit.fatal at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  rw [Files.check_init_exit_eq] at ran
  cases allowed : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at ran; contradiction
  | ok x =>
    cases x
    simp only [allowed, liftRequire, StateT.run_pure, pure_bind] at ran
    cases commit : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup)
        pid status).run ctx with
    | error err => rw [commit] at ran; contradiction
    | ok pair =>
      obtain ⟨members, mid⟩ := pair
      have ⟨listed, frame⟩ := Departs.commitGroup commit
      have less := ChildKept.fewer_threads found other
      have noFast : (members.length == mid.kernel.tasks.size) = false := by
        rw [listed, ChildKept.commit_count commit]
        exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less)
      rw [commit] at ran
      dsimp only [bind, Except.bind] at ran
      simp only [noFast, Bool.false_and, Bool.false_eq_true, ite_false] at ran
      cases ran
      exact ⟨frame.trans (Departs.uncurrent _), rfl⟩

namespace Execs

/-- The kernel the exec completion writes before cleanup: `tid`'s task replaced through an erase
and an insert, `tid` selected, and bookkeeping the exit frame does not read. -/
theorem _root_.ProvableZdr.Gate.Proof.Departs.retask (k : KernelData) (tid : Tid) (new : Task)
    (execs : Std.TreeMap Tid PendingExec compare) (reaper : Tid) (clock : TimeState) {old : Task}
    (found : k.task? tid = some old) (keeps : ExitKeeps old new)
    (child : tid ≠ pid1) (selected : k.current = some tid)
    (none : k.pendingExecs.isEmpty = true → execs.isEmpty = true)
    (filters : new.seccompFilters = old.seccompFilters := by rfl)
    (user : new.phase = .user → old.phase = .user := by exact id)
    (fault : new.signalFault = old.signalFault := by rfl) :
    Departs k { k with
      current := some tid, pendingExecs := execs, namespaceReaper := reaper
      tasks := (k.tasks.erase tid).insert tid new, time := clock } := by
  have lookup (other : Tid) :
      ({ k with
        current := some tid, pendingExecs := execs, namespaceReaper := reaper
        tasks := (k.tasks.erase tid).insert tid new, time := clock } : KernelData).task? other =
        if tid = other then some new else k.task? other := by
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase, tid_compare_eq]
    split
    · rfl
    · rfl
  refine ⟨?_, ?_, .refl _, .of_eq rfl none, rfl, fun pid g got => ⟨g, got, rfl, rfl⟩,
    ⟨.of_lookup ?_, fun chosen => ?_⟩, ?_⟩
  · intro other task got
    rw [lookup] at got
    by_cases same : tid = other
    · rw [if_pos same] at got
      subst same
      obtain rfl : new = task := Option.some.inj got
      obtain ⟨space, table, group, calls, waits, rseq, exits⟩ := keeps
      exact ⟨old, found, space, table, group, fun entry pending => ⟨calls entry pending,
        fun _ => selected⟩, waits, rseq, exits, .inl (by rw [space]; rfl)⟩
    · rw [if_neg same] at got
      exact ⟨task, got, rfl, rfl, rfl, fun _ pending => ⟨pending, fun chosen =>
        (same (Option.some.inj chosen)).elim⟩, fun _ waits => waits, id,
        fun work exiting => ⟨work, exiting⟩, .inl rfl⟩
  · intro init initFound
    refine ⟨init, ?_, rfl, rfl, id, id⟩
    rw [lookup, if_neg child]
    exact initFound
  · rw [lookup, if_neg child]
  · exact (child (Option.some.inj chosen)).elim
  · intro q t hit
    rw [lookup] at hit
    split at hit
    · subst q
      cases hit
      exact ⟨old, found, filters, user, fault⟩
    · exact ⟨t, hit, rfl, id, rfl⟩

theorem live_mem {k : KernelData} {a : Tid} {b : Task} :
    (a, b) ∈ Released.live k ↔ k.task? a = some b ∧ b.holdsResources = true := by
  have listed : (a, b) ∈ k.tasks.toList ↔ k.task? a = some b := by
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?]
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some
  simp only [Released.live, List.mem_filter, listed]

theorem le_foldl_max_keys {β : Type} (items : List (FileTableId × β)) (init : Nat) :
    init ≤ items.foldl (fun n x => max n x.1.val) init ∧
      ∀ x ∈ items, x.1.val ≤ items.foldl (fun n x => max n x.1.val) init := by
  induction items generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ mem => by cases mem⟩
  | cons y ys ih =>
    obtain ⟨base, each⟩ := ih (max init y.1.val)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) base, fun x mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_trans (Nat.le_max_right _ _) base
    · exact each x later

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- A table that exists has an identifier below the one `execve` picks for the new table. -/
theorem table_below_fold (k : KernelData) (id : FileTableId) (t : FileTable)
    (found : k.fileTable? id = some t) :
    id.val ≤ k.fileTables.foldl (fun n id _ => max n id.val) 0 := by
  have mem : (id, t) ∈ k.fileTables.toList :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
      (by simpa only [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?] using found)
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  exact (le_foldl_max_keys _ 0).2 _ mem

/-- An allocation failure the reply chooses at its point (`readIfNext (.error error)`: `ENOEXEC`
before the commit, `ENOMEM` after it; lean-x86 replaced `allocationFailed` by it). -/
theorem reads_allocationFailed (error : Errno) : Walk.Reads (readIfNext (.error error)) :=
  fun {_ _ _} ran => LinuxLemmas.Execve.Reads.readIfNext _ ran

/-- A lifted release that succeeded. -/
theorem run_liftM_gap_ok {α : Type} {x : Except String α} {ctx last : Context} {v : α}
    (ran : (liftM (Except.mapError Stop.gap x) : SysM α).run ctx = .ok (v, last)) :
    x = .ok v ∧ last = ctx := by
  cases x with
  | error err => cases ran
  | ok a => cases ran; exact ⟨rfl, rfl⟩

theorem reads_getProcess : Walk.Reads LinuxUser.Syscalls.getProcess := by
  unfold LinuxUser.Syscalls.getProcess
  repeat' reads_step

/-- A loader failure past the point of no return kills the caller's group: with PID 1 in another
group, the group's exit is only queued. -/
theorem fatal_run {ctx last : Context} {file : FileId} {out : Outcome} {tid : Tid}
    {cur init : Task} (current : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some cur) (initFound : ctx.kernel.task? pid1 = some init)
    (apart : init.process ≠ cur.process)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out, last)) : Departs ctx.kernel last.kernel ∧ out = .exits := by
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
  have step : Departs ctx.kernel (ctx.kernel.clearUnkillable cur.process) := by
    unfold KernelData.clearUnkillable
    split
    · exact Departs.modifyProcess _ _ _ (fun _ => rfl) (fun _ => rfl)
    · exact .refl _
  have peer : (ctx.kernel.clearUnkillable cur.process).task? pid1 = some init := by
    unfold KernelData.clearUnkillable
    split <;> exact initFound
  obtain ⟨departs, exits⟩ := Departs.fatal peer apart ran
  exact ⟨step.trans departs, exits⟩

/-- The release of the caller's old resources after its new task is in place: the new task is
live under a fresh descriptor table, and no other task has the old table. -/
theorem released_installed {mid built u : KernelData} {tid : Tid} {task fresh : Task}
    {files : FileTable} {es : List Event} (socks : OnlyVsockSockets mid)
    (tasks : built.tasks = mid.tasks.insert tid fresh)
    (sockets : ∀ id, built.socket? id = mid.socket? id)
    (alive : fresh.holdsResources = true)
    (above : fresh.fileTable.val = 1 + mid.fileTables.foldl (fun n id _ => max n id.val) 0)
    (tabled : mid.fileTable? task.fileTable = some files)
    (others : ∀ a b, a ≠ tid → mid.task? a = some b → b.fileTable ≠ task.fileTable)
    (released : built.releaseDepartedE [task] = .ok (u, es)) : Released.Inv built task u := by
  have lookup (a : Tid) : built.task? a = if tid = a then some fresh else mid.task? a := by
    simp only [KernelData.task?, tasks, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert, tid_compare_eq]
  refine Released.release (fun id sock got => socks id sock (sockets id ▸ got)) ?_ ?_ released
  · apply List.any_eq_false.mpr
    rintro ⟨a, b⟩ mem
    obtain ⟨got, _⟩ := live_mem.mp mem
    rw [lookup] at got
    by_cases same : tid = a
    · rw [if_pos same] at got
      obtain rfl : fresh = b := Option.some.inj got
      have below := table_below_fold mid task.fileTable files tabled
      simp only [beq_iff_eq]
      intro eq
      rw [eq] at above
      omega
    · rw [if_neg same] at got
      simpa using others a b (fun eq => same eq.symm) got
  · have mem : (tid, fresh) ∈ Released.live built :=
      live_mem.mpr ⟨by rw [lookup, if_pos rfl], alive⟩
    cases shape : Released.live built with
    | nil => rw [shape] at mem; cases mem
    | cons _ _ => rfl

/-- What a committed exec that installs its image leaves, through the kernel `mid` after the
caller's cleanup and the kernel `built` that holds the new task, table and address space before
the old ones are released. -/
structure Installed (k u : KernelData) (tid : Tid) (task : Task) : Prop where
  shape : ∃ (mid built : KernelData) (cur fresh : Task) (files table : FileTable)
      (group : Process),
    Departs k mid ∧ mid.task? tid = some cur ∧ cur.rseq = none ∧
    mid.fileTable? cur.fileTable = some files ∧
    Released.Inv built task u ∧
    built.tasks = mid.tasks.insert tid fresh ∧
    built.processes = mid.processes.insert task.process group ∧
    built.fileTables = mid.fileTables.insert fresh.fileTable table ∧
    (∃ space, built.spaces = mid.spaces.insert fresh.space space ∧
      fresh.space.val = 1 + mid.spaces.foldl (fun n id _ => max n id.val) 0 ∧
      built.pendingExecs = mid.pendingExecs) ∧
    built.openFiles = mid.openFiles ∧ built.hostFacts = mid.hostFacts ∧
    built.current = mid.current ∧
    fresh.phase = .user ∧ fresh.rseq = cur.rseq ∧ fresh.seccompFilters = cur.seccompFilters ∧ fresh.process = cur.process ∧
    fresh.fileTable.val = 1 + mid.fileTables.foldl (fun n id _ => max n id.val) 0 ∧
    (∀ fd entry, table.descriptors.get? fd = some entry →
      files.descriptors.get? fd = some entry ∧ entry.closeOnExec = false) ∧
    (∀ sig, (group.action sig).handler = Signal.SIG_DFL ∨
      (group.action sig).handler = Signal.SIG_IGN) ∧
    fresh.signalFault = cur.signalFault

set_option maxHeartbeats 3200000 in
/-- `Execve.complete` for a task other than PID 1 that leads its group and is alone in it: the
group's exit is queued (a loader failure), or the image is installed. -/
theorem complete_run {ctx last : Context} {work : PendingExec} {out : Outcome} {tid : Tid}
    {task init : Task} (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (only : ∀ other t, ctx.kernel.task? other = some t → other = tid ∨ other = pid1)
    (initFound : ctx.kernel.task? pid1 = some init) (apart : init.process ≠ task.process)
    (holds : init.holdsResources = true) (differs : init.fileTable ≠ task.fileTable)
    (ran : (Execve.complete work).run ctx = .ok (out, last)) :
    (Departs ctx.kernel last.kernel ∧ out = .exits) ∨
      (Installed ctx.kernel last.kernel tid task ∧ ∃ ip sp, out = .executes ip sp) := by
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
  have notInit : tid' ≠ pid1 := by
    intro eq
    have chosen := at4.kept.selected (eq ▸ cur4)
    exact child (Option.some.inj (current.symm.trans chosen))
  obtain rfl : tid' = tid := by
    obtain ⟨old, was, _⟩ := at4.tasks tid' task4 found4
    rcases only tid' old was with same | isInit
    · exact same
    · exact (notInit isInit).elim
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
      some (Rseq.clear { task4 with robustHead := 0, clearChildTid := 0 }) := by
    rw [kernel5, task?_setTask, if_pos rfl]
  obtain ⟨old4, was4, _, table4, group4, _⟩ := at4.tasks tid' task4 found4
  obtain rfl : task = old4 := Option.some.inj (found.symm.trans was4)
  obtain ⟨init5, initFound5, initGroup5, initTable5, initHolds5, _⟩ := at5.init init initFound
  have apart5 : init5.process ≠
      (Rseq.clear { task4 with robustHead := 0, clearChildTid := 0 }).process := by
    rw [initGroup5]
    exact fun eq => apart (eq.trans group4)
  cases work with
  | killed file _ =>
    dsimp only at ran
    obtain ⟨died, exits⟩ := fatal_run current5 found5 initFound5 apart5 ran
    exact .inl ⟨at5.trans died, exits⟩
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed, c6, asked, ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      obtain ⟨died, exits⟩ := fatal_run (same6 ▸ current5) (same6 ▸ found5) (same6 ▸ initFound5)
        apart5 ran
      exact .inl ⟨at5.trans (same6 ▸ died), exits⟩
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
      obtain ⟨u, c10, lifted, ran⟩ := run_bind_ok ran
      have released := KernelData.releaseDepartedE_of_ok (run_liftM_gap_ok lifted).1
      obtain ⟨_, c11, setRun, tail⟩ := run_bind_ok ran
      rw [setReleased_run] at setRun
      cases setRun
      cases tail
      have at6 : Departs ctx.kernel c6.kernel := by rw [same6]; exact at5
      have socks6 : OnlyVsockSockets c6.kernel := by rw [same6]; exact socks5
      have found6 : c6.kernel.task? tid' = some cur9 := by
        have chosen := isCurrent9
        rw [same8] at chosen
        simpa [KernelData.currentTask?, same6, current5] using chosen
      obtain rfl : Rseq.clear { task4 with robustHead := 0, clearChildTid := 0 } = cur9 :=
        Option.some.inj (found5.symm.trans (same6 ▸ found6))
      have table6 : c6.kernel.fileTable? task4.fileTable = some files := by
        have chosen := tabled
        simp only [KernelData.currentFileTable?, KernelData.currentTask?, same6, current5,
          Option.bind_some, found5] at chosen
        rw [same6]
        exact chosen
      have inv := released_installed (tid := tid') (task := task) socks6 (by rfl)
        (by intro id; rfl) (by rfl) (by rfl) (table4 ▸ table6)
        (fun a b ne got => by
          obtain ⟨old, was, _⟩ := at6.tasks a b got
          rcases only a old was with same | isInit
          · exact (ne same).elim
          · subst isInit
            obtain rfl : init5 = b := Option.some.inj ((same6 ▸ initFound5).symm.trans got)
            rw [initTable5]
            exact differs)
        released
      refine .inr ⟨⟨c6.kernel, _, _, _, files, _, _, at6, found6, rfl, table6, inv,
        rfl, rfl, rfl, ⟨_, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun fd entry got => ?_,
        fun sig => Files.after_exec_actions {} _ sig, rfl⟩, _, _, rfl⟩
      have shape : (if c6.kernel.fileTableShared tid' task.fileTable = true then files.copy
          else files).closeOnExec.descriptors =
          files.descriptors.filter (fun _ e => !e.closeOnExec) := by
        split <;> rfl
      rw [shape] at got
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_filter'] at got
      obtain ⟨present, open'⟩ := Option.filter_eq_some_iff.mp got
      exact ⟨by simpa only [Std.TreeMap.get?_eq_getElem?] using present, by simpa using open'⟩

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- The fields after an exec that installs its image, for a caller that ran the gate before: the
new task has no saved entry, and its descriptors are the ones the old table kept across
`execve`, which the gate child's rule makes the three standard pipe ends. -/
theorem fields {s : KernelState} {k u : KernelData} {tid : Tid} {task init : Task}
    (start : Fields s k) (installed : Installed k u tid task) (child : tid ≠ pid1)
    (found : k.task? tid = some task)
    (gateClass : childExecutable { s with external := k } tid ≠ some 4)
    (only : ∀ other t, k.task? other = some t → other = tid ∨ other = pid1)
    (initFound : k.task? pid1 = some init) (holds : init.holdsResources = true)
    (initTable : (k.fileTable? init.fileTable).isSome = true) : Fields s u := by
  obtain ⟨mid, built, cur, fresh, files, table, group, departs, foundMid, rseqCur, tableMid, inv,
    tasksEq, groupsEq, tablesEq, ⟨space, spacesEq, spaceAbove, execsEq⟩, filesEq, hostEq, currentEq, user, rseqFresh,
    _, procFresh, above, closes, actions, _⟩ := installed.shape
  have atMid : Fields s mid :=
    ⟨start.gate.of_departs (s := { s with external := k }) (u := { s with external := mid })
        (fun other got => by
          obtain rfl := Option.some.inj (initFound.symm.trans got)
          exact initTable) departs,
      start.fds.of_departs (s := { s with external := k }) (u := { s with external := mid }) departs,
      start.rseq.of_departs (s := { s with external := k }) (u := { s with external := mid }) departs,
      departs.ready start.ready⟩
  obtain ⟨init5, initMid, _, _, initHolds, initKept⟩ := departs.init init initFound
  obtain ⟨initFiles, initTabled⟩ := Option.isSome_iff_exists.mp (initKept initTable)
  have apart : fresh.fileTable ≠ init5.fileTable := by
    intro eq
    have below := table_below_fold mid init5.fileTable initFiles initTabled
    rw [← eq] at below
    omega
  have taskAt (x : Tid) : u.task? x = if tid = x then some fresh else mid.task? x := by
    simp only [KernelData.task?, inv.tasks, tasksEq, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert, tid_compare_eq]
  have builtTable (id : FileTableId) : built.fileTable? id =
      if compare fresh.fileTable id = .eq then some table else mid.fileTable? id := by
    simp only [KernelData.fileTable?, tablesEq, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert]
  have openAt {id : OpenFileId} {file : OpenFile}
      (got : u.openFiles.openFiles.get? id = some file) :
      ∃ before, mid.openFiles.openFiles.get? id = some before ∧ file.status = before.status ∧
        TargetKept before.target file.target := by
    obtain ⟨before, was, status, target⟩ := inv.files.opened id file got
    exact ⟨before, filesEq ▸ was, status, target⟩
  have childOnly : ∀ x t', x ≠ pid1 → u.task? x = some t' → x = tid ∧ t' = fresh := by
    intro x t' ne got
    rw [taskAt] at got
    by_cases same : tid = x
    · rw [if_pos same] at got
      exact ⟨same.symm, (Option.some.inj got).symm⟩
    · rw [if_neg same] at got
      obtain ⟨old, was, _⟩ := departs.tasks x t' got
      rcases only x old was with mine | isInit
      · exact (same mine.symm).elim
      · exact (ne isInit).elim
  have initU : u.task? pid1 = some init5 := by
    rw [taskAt, if_neg child]
    exact initMid
  have pipe {target : OpenTarget} (piped : ∃ id, target = .pipe id) : PlainTarget target := by
    obtain ⟨_, rfl⟩ := piped
    exact ⟨nofun, nofun, nofun⟩
  have stdio {fd} {after before : OpenFile} (status : after.status = before.status)
      (target : TargetKept before.target after.target) (held : ChildStdio fd before) :
      ChildStdio fd after := by
    have same := target.eq (pipe held.pipe)
    unfold ChildStdio; rw [status, same]; exact held
  have classMid : childExecutable { s with external := mid } tid ≠ some 4 := by
    obtain ⟨old, was, _, _, _, _, _, _, _, kind⟩ := departs.tasks tid cur foundMid
    obtain rfl : task = old := Option.some.inj (found.symm.trans was)
    rcases kind with same | ⟨gone, _⟩
    · intro bad
      apply gateClass
      simp only [childExecutable, found, foundMid, Option.bind_some] at bad ⊢
      rw [← same]
      exact bad
    · rw [gone] at tableMid
      cases tableMid
  have freshEntry : ∀ tb fd entry file, u.fileTable? fresh.fileTable = some tb →
      tb.descriptors.get? fd = some entry →
      u.openFiles.openFiles.get? entry.openFileId = some file →
      entry.closeOnExec = false ∧ ChildStdio fd file := by
    intro tb fd entry file tabled slot opened
    obtain ⟨before, wasBuilt, sub⟩ := inv.tables _ _ tabled
    rw [builtTable, if_pos Std.ReflCmp.compare_self] at wasBuilt
    obtain rfl : table = before := Option.some.inj wasBuilt
    obtain ⟨inFiles, kept⟩ := closes fd entry (sub fd entry slot)
    obtain ⟨prior, wasOpen, status, target⟩ := openAt opened
    exact ⟨kept, stdio status target
      ((atMid.fds.gate tid cur files fd entry prior child foundMid classMid tableMid inFiles
        wasOpen).1 kept)⟩
  have initClass : ∀ t0, u.task? pid1 = some t0 →
      childExecutable { s with external := u } pid1 = some 3 := by
    intro t0 got
    obtain rfl : init5 = t0 := Option.some.inj (initU.symm.trans got)
    have atGate := atMid.gate.init init5 initMid
    simp only [childExecutable, initMid, Option.bind_some] at atGate
    obtain ⟨sp0, spaced, _⟩ := Option.bind_eq_some_iff.mp atGate
    have other : fresh.space ≠ init5.space := by
      intro eq
      have below := Forks.space_below mid init5.space sp0 spaced
      rw [← eq] at below
      omega
    have builtSpace : built.space? init5.space = mid.space? init5.space := by
      simp only [KernelData.space?, spacesEq, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_insert]
      rw [if_neg (fun eq => other (Std.LawfulEqCmp.eq_of_compare eq))]
    have builtInit : built.task? pid1 = some init5 := by
      simp only [KernelData.task?, tasksEq, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_insert, tid_compare_eq]
      rw [if_neg child]
      simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using initMid
    simp only [childExecutable, initU, Option.bind_some]
    rcases inv.spaces init5.space with same | ⟨mine, unshared, _⟩
    · rw [same, builtSpace]
      exact atGate
    · have mem : (pid1, init5) ∈ Released.live built :=
        live_mem.mpr ⟨builtInit, initHolds holds⟩
      have no := List.any_eq_false.mp unshared _ mem
      simp [mine] at no
  refine ⟨⟨?_, ?_, initClass, inv.files.execs (by rw [execsEq]; exact atMid.gate.noExec)⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro x ne ref _
    obtain ⟨_, got, pending⟩ := pendingSyscall_lookup ref
    obtain ⟨_, same⟩ := childOnly x _ ne got
    rw [same, user] at pending
    cases pending
  · intro x t' entry ne got waits _
    obtain ⟨_, same⟩ := childOnly x t' ne got
    rw [same, user] at waits
    rcases waits with ⟨_, bad⟩ | ⟨_, bad⟩ <;> cases bad
  · intro t0 tb fd entry got tabled slot opened
    obtain rfl : init5 = t0 := Option.some.inj (initU.symm.trans got)
    obtain ⟨before, wasBuilt, sub⟩ := inv.tables _ _ tabled
    rw [builtTable, if_neg (fun eq => apart (Std.LawfulEqCmp.eq_of_compare eq))] at wasBuilt
    obtain ⟨file, live⟩ := Option.isSome_iff_exists.mp opened
    obtain ⟨prior, wasOpen, _⟩ := openAt live
    exact atMid.fds.parent init5 before fd entry initMid wasBuilt (sub fd entry slot)
      (by rw [wasOpen]; rfl)
  · intro x t' tb fd entry file ne got _ tabled slot opened
    obtain ⟨_, same⟩ := childOnly x t' ne got
    subst same
    obtain ⟨kept, held⟩ := freshEntry tb fd entry file tabled slot opened
    exact ⟨fun _ => held, fun closing => by rw [kept] at closing; cases closing⟩
  · intro x fd file ne _ held
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
    obtain ⟨t', got, tb, tabled, entry, slot, opened⟩ := held
    obtain ⟨_, same⟩ := childOnly x t' ne got
    subst same
    exact .inl (freshEntry tb fd entry file tabled slot opened).2
  · intro x t' init' ne got initGot
    obtain ⟨_, same⟩ := childOnly x t' ne got
    obtain rfl : init5 = init' := Option.some.inj (initU.symm.trans initGot)
    rw [same]
    exact apart
  · intro x t' got
    rw [taskAt] at got
    by_cases same : tid = x
    · rw [if_pos same] at got
      obtain rfl : fresh = t' := Option.some.inj got
      rw [rseqFresh]
      exact rseqCur
    · rw [if_neg same] at got
      exact atMid.rseq x t' got
  · have root := atMid.ready.root
    rw [← hostEq, ← inv.host] at root
    exact root
  · rw [initU, ← initMid]
    exact atMid.ready.init
  · intro pid p got sig
    simp only [KernelData.process?, inv.processes, groupsEq, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert] at got
    split at got
    · obtain rfl : group = p := Option.some.inj got
      exact actions sig
    · exact atMid.ready.actions pid p
        (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got) sig

end Execs

end ProvableZdr.Gate.Proof
