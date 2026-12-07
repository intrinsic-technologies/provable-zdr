import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecRead

/-! # The child's descriptor table across a committed `execve`

`ClearAt k T`: the descriptor table at `T` reserves no slot. `Clear k tid`: the table of task
`tid` reserves none.

`complete_table` is a copy of `Sub.ExecIsolation.complete_values` that also names the table the commit
installs: `FileTable.closeOnExec` of the caller's table, or of its `FileTable.copy` when shared.
Neither keeps a reserved slot the caller's table did not have. `exec_clear` is the matching copy
of `Sub.ExecIsolation.exec_read`, through the stack-growth retries and the driver release: a committed
`execve` whose caller's table reserves no slot leaves the caller with a table that reserves none.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedReserved
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The descriptor table at `T` reserves no slot. -/
def ClearAt (k : KernelData) (T : FileTableId) : Prop :=
  ∀ table, k.fileTable? T = some table → ∀ n, table.reserved.contains n = false

/-- The descriptor table of task `tid` reserves no slot. -/
def Clear (k : KernelData) (tid : Tid) : Prop :=
  ∀ t, k.task? tid = some t → ClearAt k t.fileTable

theorem ClearAt.of_tables {k u : KernelData} {T : FileTableId} (old : ClearAt k T)
    (same : u.fileTables = k.fileTables) : ClearAt u T := by
  intro table found
  exact old table (by simpa only [KernelData.fileTable?, same] using found)

/-- Close-on-exec, of the table or of its unshared copy, keeps no reserved slot the table lacked. -/
theorem closeOnExec_clear {files : FileTable} (b : Bool) (none : ∀ n, files.reserved.contains n = false) :
    ∀ n, (if b = true then files.copy else files).closeOnExec.reserved.contains n = false := by
  intro n
  cases b
  · exact none n
  · simp [FileTable.closeOnExec, FileTable.copy]

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedReserved

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.SeedReserved
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk Execs Procs
  Procs.ExecCall
open ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedReserved

set_option quotPrecheck false in
local notation "ExecFatal" =>
  privconst% ProvableZdr.Gate.Proof.Machine.ProcessExecComplete ProvableZdr.Gate.Proof.Procs.ExecCall.fatal

set_option maxHeartbeats 3200000 in
/-- Copy (`Sub.ExecIsolation.complete_values`), also naming the table the commit installs.
A commit that starts a new program installed an image. `mid` is the kernel after the caller's
cleanup, `built` the kernel with the new task, group, descriptor table and address space in place,
and the result is `built` after the release of the caller's old resources. -/
theorem complete_table {ctx last : Context} {tid task entry child work ip sp}
    (h : HandlerState child ctx.kernel) (net : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (.executes ip sp, last)) :
    ∃ (file : FileId) (executable : Loader.Executable) (input : Loader.Input) (choice : Loader.Choice)
      (layout : Loader.Layout) (stackLimit : ResourceLimit) (interpreter : Option Loader.Interpreter)
      (mid built : KernelData) (fresh : Task) (proc group : Process) (es : List Event),
      work = .install file executable input choice layout stackLimit interpreter ∧
      ip = Loader.entryPoint executable choice interpreter ∧ sp = layout.stackPointer ∧
      mid.current = some tid ∧ mid.task? tid = some (execClean task) ∧
      mid.process? task.process = some proc ∧
      mid.processes = (ctx.kernel.modifyProcess task.process
        fun p => { p with exitedLeader := none, signalTarget := none }).processes ∧
      mid.fileSystem = ctx.kernel.fileSystem ∧ mid.hostFacts = ctx.kernel.hostFacts ∧
      ctx.kernel.backing.nextPage ≤ mid.backing.nextPage ∧
      built.tasks = mid.tasks.insert tid fresh ∧
      built.spaces = mid.spaces.insert fresh.space
        (layout.image executable input choice mid.backing (some file) interpreter).space ∧
      built.backing = (layout.image executable input choice mid.backing (some file) interpreter).backing ∧
      built.processes = mid.processes.insert task.process group ∧
      group.limits = proc.limits.insert RLIMIT_STACK stackLimit ∧
      built.current = mid.current ∧ built.fileSystem = mid.fileSystem ∧
      mid.pipes = ctx.kernel.pipes ∧ mid.openFiles = ctx.kernel.openFiles ∧
      mid.fileTables = ctx.kernel.fileTables ∧
      built.pipes = mid.pipes ∧ built.openFiles = mid.openFiles ∧
      (∃ files table, ctx.kernel.fileTable? task.fileTable = some files ∧
        built.fileTables = mid.fileTables.insert fresh.fileTable table ∧
        ((∀ n, files.reserved.contains n = false) → ∀ n, table.reserved.contains n = false)) ∧
      fresh.fileTable.val = 1 + mid.fileTables.foldl (fun n id _ => max n id.val) 0 ∧
      fresh = { execClean task with
        space := fresh.space, fileTable := fresh.fileTable, phase := .user
        credentials := { task.credentials with
          suid := task.credentials.euid, sgid := some task.credentials.egid,
          fsuid := task.credentials.euid, fsgid := task.credentials.egid,
          capabilities := .empty, permittedCapabilities := .empty, keepCaps := false,
          processLimitFlag := .clear }
        name := Loader.execName input.execfn
        signalStack := { flags := task.signalStack.flags }, shstkFeaturesLocked := 0 } ∧
      HandlerState child built ∧ OnlyVsockSockets built ∧
      built.releaseDepartedE [task] = .ok (last.kernel, es) := by
  have leader := congrArg ProcessId.leaderTid (h.facts.leaders tid task found)
  change task.process.leaderTid = tid at leader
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
  obtain rfl : task = running := by simpa [KernelData.currentTask?, current, found] using cur
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  have ran := Walk.run_unless ran
  simp only [leader, beq_self_eq_true, ite_true] at ran
  obtain ⟨_, c3, set, ran⟩ := run_bind_ok ran
  obtain ⟨v4, c4, cleaned, ran⟩ := run_bind_ok ran
  have cleaned' : (Exit.cleanup tid task (Exit.mmShared c3.kernel tid task)).run c3 = .ok ((),c4) := by
    cases set; exact cleaned
  have cleanup {c : Context} (before : HandlerState child c.kernel)
      (atTid : c.kernel.task? tid = some {task with threadOrder := 0})
      (selected : c.kernel.current = some tid)
      (run : (Exit.cleanup tid task (Exit.mmShared c.kernel tid task)).run c = .ok ((),c4)) :
      HandlerState child c4.kernel ∧ c4.kernel.current = some tid ∧
        c4.kernel.task? tid = some {task with threadOrder := 0} := by
    have frame := MemoryFrame.exitCleanup before.facts.waits run
    refine ⟨before.memory frame, ?_⟩
    have carry {u : KernelData} (fr : MemoryFrame c.kernel u) : u.current = some tid ∧
        u.task? tid = some {task with threadOrder := 0} := by cases fr; exact ⟨selected, atTid⟩
    exact carry frame
  have start : HandlerState child c3.kernel ∧ c3.kernel.task? tid = some {task with threadOrder := 0} := by
    cases set
    apply beforeCleanup h off found ph <;> rfl
  have sel3 : c3.kernel.current = some tid := by cases set; rfl
  obtain ⟨h4,cur4,row4⟩ := cleanup start.1 start.2 sel3 cleaned'
  have net3 : OnlyVsockSockets c3.kernel := by cases set; exact fun id sock hit => net id sock hit
  have net4 : OnlyVsockSockets c4.kernel := Files.exit_cleanup_protocols _ _ _ net3 cleaned'
  obtain ⟨_, c5, modded, ran⟩ := run_bind_ok ran
  obtain ⟨tid', task4, sel4, hit4, eq5⟩ := run_modifyCurrentTask modded
  obtain rfl : tid' = tid := Option.some.inj (sel4.symm.trans cur4)
  obtain rfl : task4 = {task with threadOrder := 0} := Option.some.inj (hit4.symm.trans row4)
  let clean := Rseq.clear {{task with threadOrder := 0} with robustHead := 0, clearChildTid := 0}
  have regs := row_rseq h4.facts.tasks hit4
  have h5 : HandlerState child c5.kernel := by
    rw [eq5]
    exact h4.setTask hit4 clean (by simp only [rowView, clean, Rseq.clear, regs.1, regs.2]; rfl) rfl rfl
  have sel5 : c5.kernel.current = some tid' := by rw [eq5]; exact sel4
  have row5 : c5.kernel.task? tid' = some clean := by rw [eq5,task?_setTask,ite_eq_left rfl]
  have net5 : OnlyVsockSockets c5.kernel := by rw [eq5]; exact fun id sock hit => net4 id sock hit
  have midFrame : c5.kernel.processes = (ctx.kernel.modifyProcess task.process
        fun p => { p with exitedLeader := none, signalTarget := none }).processes ∧
      c5.kernel.fileSystem = ctx.kernel.fileSystem ∧ c5.kernel.hostFacts = ctx.kernel.hostFacts := by
    rw [eq5]
    have frame := MemoryFrame.exitCleanup start.1.facts.waits cleaned'
    have same {k u} (fr : MemoryFrame k u) : u.processes = k.processes ∧ u.fileSystem = k.fileSystem ∧
        u.hostFacts = k.hostFacts := by
      cases fr; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨groups, tree, host⟩ := same frame
    cases set
    exact ⟨groups, tree, host⟩
  have tables5 : c5.kernel.pipes = ctx.kernel.pipes ∧ c5.kernel.openFiles = ctx.kernel.openFiles ∧
      c5.kernel.fileTables = ctx.kernel.fileTables := by
    rw [eq5]
    have frame := MemoryFrame.exitCleanup start.1.facts.waits cleaned'
    have same {k u} (fr : MemoryFrame k u) : u.pipes = k.pipes ∧ u.openFiles = k.openFiles ∧
        u.fileTables = k.fileTables := by
      cases fr; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨pipes, opened, tables⟩ := same frame
    cases set
    exact ⟨pipes, opened, tables⟩
  have pages5 : ctx.kernel.backing.nextPage ≤ c5.kernel.backing.nextPage := by
    rw [eq5]
    have bound := stores_nextPage (MemoryFrame.exitCleanup_edits start.1.facts.waits cleaned')
    cases set
    exact bound
  cases work with
  | killed file _ => exact nomatch (ExecFatal h5 sel5 row5 off ran).2.1
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed,c6,asked,ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact nomatch (ExecFatal (same6 ▸ h5) (same6 ▸ sel5) (same6 ▸ row5) off ran).2.1
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ran
      have ran := Transfers.run_get_bind ran
      obtain ⟨files,c7,gotTable,ran⟩ := run_bind_ok ran
      rw [(Transfers.run_getFileTable gotTable).1] at ran
      obtain ⟨proc,c8,gotProc,ran⟩ := run_bind_ok ran
      have same8 := reads_getProcess gotProc
      obtain ⟨cur9,c9,gotCur,ran⟩ := run_bind_ok ran
      have at9 := (run_getCurrentTask gotCur).2
      obtain ⟨uc10,c10,liftedc10,ran⟩ := run_bind_ok ran
      have released := KernelData.releaseDepartedE_of_ok (run_liftM_gap_ok liftedc10).1
      obtain ⟨_,c10',setRunc10,tailc10⟩ := run_bind_ok ran
      rw [setReleased_run] at setRunc10
      cases setRunc10
      cases tailc10
      have row6 : c6.kernel.task? tid' = some clean := same6 ▸ row5
      have sel6 : c6.kernel.current = some tid' := same6 ▸ sel5
      rw [same8] at at9
      simp only [KernelData.currentTask?,sel6,Option.bind_some,row6,Option.some.injEq] at at9
      subst cur9
      have was := (run_getProcess gotProc).2
      simp only [KernelData.currentProcess?,KernelData.currentTask?,sel6,Option.bind_some,row6] at was
      let sourceOfRelease {k : KernelData} {t : Task} {u events}
          (_ : k.releaseDepartedE [t] = .ok (u, events)) := k
      let built := sourceOfRelease released
      have hBuilt : HandlerState child built := by
        unfold built sourceOfRelease
        exact Procs.ExecCall.installed (same6 ▸ h5) off row6 ph was sel6 rfl rfl
          ⟨⟨rfl,rfl,id,id⟩,rfl,rfl⟩ rfl rfl rfl rfl rfl (Files.after_exec_actions {} _)
          _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have netBuilt : OnlyVsockSockets built := fun id sock hit => net5 id sock (same6 ▸ hit)
      have frame6 : c6.kernel.processes = (ctx.kernel.modifyProcess task.process
            fun p => { p with exitedLeader := none, signalTarget := none }).processes ∧
          c6.kernel.fileSystem = ctx.kernel.fileSystem ∧ c6.kernel.hostFacts = ctx.kernel.hostFacts := by
        rw [same6]; exact midFrame
      have pages6 : ctx.kernel.backing.nextPage ≤ c6.kernel.backing.nextPage := by
        rw [same6]; exact pages5
      have tables6 : c6.kernel.pipes = ctx.kernel.pipes ∧ c6.kernel.openFiles = ctx.kernel.openFiles ∧
          c6.kernel.fileTables = ctx.kernel.fileTables := by
        rw [same6]; exact tables5
      have tab := (Transfers.run_getFileTable gotTable).2
      simp only [KernelData.currentFileTable?, KernelData.currentTask?, sel6, Option.bind_some, row6] at tab
      have got : ctx.kernel.fileTable? task.fileTable = some files := by
        rw [← tab]
        simp only [KernelData.fileTable?, tables6.2.2]
        rfl
      exact ⟨file, executable, input, choice, layout, stackLimit, interpreter, c6.kernel, built, _, proc,
        _, _,
        rfl, rfl, rfl, sel6, row6, was, frame6.1, frame6.2.1, frame6.2.2, pages6, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        tables6.1, tables6.2.1, tables6.2.2, rfl, rfl,
        ⟨files, _, got, rfl, fun none => closeOnExec_clear _ none⟩, rfl,
        rfl, hBuilt, netBuilt, released⟩

open scoped LinuxUserProofs.VM.FileTableOrder in
set_option maxHeartbeats 1600000 in
/-- Copy (`Sub.ExecIsolation.exec_read`): a committed `execve` whose caller's table reserves no slot
leaves the caller with a table that reserves none. -/
theorem exec_clear {s : KernelState} {tid : Tid} {r : Syscalls.Result} {answers} {ip sp : Nat}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (out : r.outcome = .executes ip sp) (clear : ClearAt s.external call.task.fileTable) :
    Clear r.kernel tid := by
  obtain ⟨child, facts⟩ := mi.procs
  obtain ⟨cur, found, ph⟩ := pendingSyscall_lookup call
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_, _, regs⟩ := mi.pid1Ctx.pending found ph
    have listed := regs.1.allowed
    rw [nr] at listed; exact absurd listed (by decide)
  rw [nr] at ran
  unfold Syscalls.execute at ran
  have which : catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) := rfl
  rw [which] at ran
  obtain ⟨last, run, eq⟩ := runOutcome_ok ran
  rw [out] at run
  have run := driver_executes run
  rw [eq]
  refine KernelFrame.stack_retries_with
    (S := fun k => ClearAt k call.task.fileTable ∧ HandlerState child k ∧ OnlyVsockSockets k ∧
      k.current = some tid ∧ k.task? tid = some call.task)
    (Q := fun o u => o = .executes ip sp → Clear u tid)
    ⟨clear, .of_machine mi facts, mi.sockets, cur, found⟩ ?_ ?_ run rfl
  · intro c id start count rem stack held failed boundary
    refine ⟨held.1.of_tables ?_, held.2.1.grow .., ?_⟩
    · unfold StackGrowth.grow
      split <;> rfl
    · unfold StackGrowth.grow
      split <;> exact held.2.2
  · intro c u value held one isExec
    subst isExec
    obtain ⟨hS, h, net, current, row⟩ := held
    have alone : ((c.kernel.threadsInOrder call.task.process).filter
        (fun x => x.1 != tid)).isEmpty = true := by
      rw [ExitGroupCall.members h.facts.leaders row]; simp
    obtain ⟨allocation, space, path, c3, c5, file, process, configuration, stackLimit, c8, c11,
      input, contents, executable, interpreter, choice, work, c', isSpace, copied, k3, ranOpen, _,
      isProcess, conf, limit, k8, ranInput, gotContents, readExe, noInterp, possible, shape, atEnd, _,
      done⟩ := execute_values current row alone one
    have h1 : HandlerState child c'.kernel := by
      rw [atEnd]
      exact h.setTask row _ (by
        obtain ⟨_, flag⟩ := row_rseq h.facts.tasks row
        unfold rowView Rseq.scheduleRefresh LinuxLemmas.Execve.limitCleared
        simp only [flag]; cases call.task.rseq <;> rfl) rfl rfl
    have row1 : c'.kernel.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)) := by
      rw [atEnd]; simp only [task?_setTask, ite_true]
    obtain ⟨file', executable', input', choice', layout', stackLimit', interpreter', mid, built, fresh, proc,
      group, es, isWork, ipEq, spEq, midCur, midTask, midProc, midProcs, midFs, midHost, midPages, tasks,
      spaces, backing, procs, limits, bCur, bFs, mPipes, mOpen, mTables, bPipes, bOpen,
      ⟨files, table, tabled, bTables, cleared⟩, above, freshEq, hBuilt, netBuilt, released⟩ :=
      complete_table h1 (by rw [atEnd]; exact fun id sock hit => net id sock hit)
        (by rw [atEnd]; exact current) row1 ph off done
    have refreshed : (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)).fileTable =
        call.task.fileTable := rfl
    rw [refreshed] at tabled
    have none : ∀ n, files.reserved.contains n = false := by
      have atC : c.kernel.fileTable? call.task.fileTable = some files := by
        have same : c'.kernel.fileTables = c.kernel.fileTables := by rw [atEnd]; rfl
        simpa only [KernelData.fileTable?, same] using tabled
      exact hS files atC
    intro t found' tbl tab' n
    have rel := KernelFrame.release_spaces hBuilt.noKvm netBuilt released
    have here : built.task? tid = some fresh := by
      simp only [KernelData.task?, tasks, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
        tid_compare_eq, ite_true]
    have atU : u.kernel.task? tid = some fresh := by simpa only [KernelData.task?, rel.tasks] using here
    obtain rfl : t = fresh := Option.some.inj (found'.symm.trans atU)
    have apart : (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)).fileTable ≠ t.fileTable := by
      have below := table_below_fold mid call.task.fileTable files
        (by simpa only [KernelData.fileTable?, mTables] using tabled)
      intro same
      have same' : t.fileTable = call.task.fileTable := same.symm
      rw [same'] at above
      omega
    have kept := KernelFrame.release_other_table hBuilt.noKvm netBuilt apart released
    have freshRow : built.fileTable? t.fileTable = some table := by
      simp only [KernelData.fileTable?, bTables, Std.TreeMap.get?_eq_getElem?]
      exact Std.TreeMap.getElem?_insert_self
    rw [kept.table, freshRow] at tab'
    cases tab'
    exact cleared none n

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.SeedReserved
