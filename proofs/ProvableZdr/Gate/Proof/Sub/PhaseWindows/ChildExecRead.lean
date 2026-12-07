import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExitRead
import ProvableZdr.Gate.Proof.Machine.ProcessExec
import ProvableZdr.Gate.LinuxLemmas.LayoutImage

/-! # A child's exec handler preserves PID 1's pages

The catalog's row 59 preserves the open descriptions, pipes and sealed file pages.
For the child's address-space replacement, the page origins come from the loader:
the new space uses pages at or above the old cursor, while PID 1 keeps space zero.
The byte and isolation projections share the same proof. -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExecRead
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open KernelFrame Procs Execs Walk ChildExitRead Sub.ExecIsolation.IsolationProof

private theorem install_step {k u : KernelData} {tid : Tid} {fresh : Task}
    (off : tid ≠ pid1) (layout : Loader.Layout) (exe : Loader.Executable)
    (input : Loader.Input) (choice : Loader.Choice) (file : FileId)
    (interpreter : Option Loader.Interpreter)
    (assigned : fresh.space.val = 1 + k.spaces.foldl (fun n id _ => max n id.val) 0)
    (tasks : u.tasks = k.tasks.insert tid fresh)
    (spaces : u.spaces = k.spaces.insert fresh.space
      (layout.image exe input choice k.backing (some file) interpreter).space)
    (store : u.backing = (layout.image exe input choice k.backing (some file) interpreter).backing)
    (files : u.fileSystem = k.fileSystem) : ExitStep k u := by
  have away : fresh.space ≠ ⟨0⟩ := by
    intro eq
    rw [eq] at assigned
    change 0 = 1 + _ at assigned
    omega
  have zero : u.space? ⟨0⟩ = k.space? ⟨0⟩ := by
    change u.spaces[(⟨0⟩ : AddressSpaceId)]? = _
    rw [spaces, Std.TreeMap.getElem?_insert, ite_eq_right (fun eq => away (Std.LawfulEqCmp.eq_of_compare eq))]
    rfl
  obtain ⟨cursor, read, _, below⟩ :=
    LinuxLemmas.Layout.image_backing layout exe input choice k.backing (some file) interpreter
  have grows : k.backing.nextPage ≤ u.backing.nextPage := store ▸ cursor
  have keepPage {pb} (old : IsolatedPage k pb) : IsolatedPage u pb :=
    ⟨old.1.execImageInstall old.2.1 tid fresh layout exe input choice file interpreter assigned tasks
      spaces,
     Nat.lt_of_lt_of_le old.2.1 grows, files ▸ old.2.2⟩
  have bound : PageAlloc k → PageAlloc u := by
    intro old
    refine ⟨fun sp vm q p pg => Nat.lt_of_lt_of_le (old.parent sp (zero ▸ vm) q p pg) grows,
      ?_, fun p mem => Nat.lt_of_lt_of_le (old.files p (files ▸ mem)) grows,
      fun a p page => files ▸ old.apart a p (page.of_parent_space zero.symm)⟩
    intro id t child found
    have row : id = tid ∧ t = fresh ∨ k.task? id = some t := by
      change u.tasks[id]? = some t at found
      rw [tasks, Std.TreeMap.getElem?_insert] at found
      split at found
      · exact .inl ⟨(Std.LawfulEqCmp.eq_of_compare (by assumption)).symm, (Option.some.inj found).symm⟩
      · exact .inr found
    have newBound (sp) (same : t.space = fresh.space) (vm : u.space? t.space = some sp) :
        ∀ q p : Nat, (sp.pages[q]?).bind (·.backing) = some p → p < u.backing.nextPage := by
      change u.spaces[t.space]? = some sp at vm
      rw [same, spaces, Std.TreeMap.getElem?_insert] at vm
      simp at vm
      subst sp
      rw [store]
      exact below
    rcases row with ⟨rfl, rfl⟩ | was
    · exact ⟨away, fun sp vm => newBound sp rfl vm⟩
    · obtain ⟨apart, prior⟩ := old.peers id t child was
      refine ⟨apart, fun sp vm => ?_⟩
      by_cases same : t.space = fresh.space
      · exact newBound sp same vm
      · change u.spaces[t.space]? = some sp at vm
        rw [spaces, Std.TreeMap.getElem?_insert,
          ite_eq_right (fun eq => same (Std.LawfulEqCmp.eq_of_compare eq).symm)] at vm
        exact fun q p pg => Nat.lt_of_lt_of_le (prior sp vm q p pg) grows
  refine ⟨⟨bound, fun _ a m p mapped _ _ safe => ⟨?_, keepPage safe, ?_⟩⟩,
    fun iso alloc => ⟨fun sp vm a m p mapped back => keepPage (iso sp (zero ▸ vm) a m p mapped back),
      bound alloc⟩, fun held => held.of_row ?_, fun _ => zero⟩
  · rw [zero]; exact mapped
  · rw [store]; exact fun off bound => read p off safe.2.1 bound
  · change u.tasks[pid1]? = _
    rw [tasks, Std.TreeMap.getElem?_insert,
      ite_eq_right (fun eq => off (Std.LawfulEqCmp.eq_of_compare eq))]
    rfl

private theorem set_child {k : KernelData} {tid : Tid} {t : Task} (row : k.task? tid = some t)
    (off : tid ≠ pid1) (fresh : Task) (space : fresh.space = t.space) :
    ExitStep k (k.setTask tid fresh) := by
  have step := PageStep.setTask k tid fresh row space.symm
  exact ⟨ParentReads.of_same step, Keeps.same step rfl,
    fun held => held.of_row (by rw [task?_setTask, ite_eq_right off]), fun _ => rfl⟩

-- The process frame identifies the fatal exit with the commit of the caller’s group.
private theorem fatal {base : KernelData} {ctx last : Context} {file out tid caller child}
    (h : HandlerState child ctx.kernel) (old : ExitStep base ctx.kernel) (current : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some caller) (off : tid ≠ pid1)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out,last)) : ExitStep base last.kernel := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  intro ran
  obtain ⟨running, c1, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, isCurrent⟩ := run_getCurrentTask gotTask
  rw [eq1] at ran
  obtain rfl : caller = running := by simpa [KernelData.currentTask?, current, found] using isCurrent
  obtain ⟨_, c2, logged, ran⟩ := run_bind_ok ran
  cases logged
  obtain ⟨_, c3, cleared, ran⟩ := run_bind_ok ran
  cases cleared
  have diff : caller.process ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid
    ((h.facts.leaders tid caller found).symm.trans eq))
  have clear : ctx.kernel.clearUnkillable caller.process = ctx.kernel := by simp [KernelData.clearUnkillable, diff]
  have body {c : Context} (same : c.kernel = ctx.kernel)
      (run : (Exit.fatal caller.process (.killed Signal.SIGSEGV true)).run c = .ok (out,last)) :
      ExitStep base last.kernel := by
    obtain ⟨p,group⟩ := row_process h.facts.tasks found
    obtain ⟨parent,parentAt,root⟩ := Option.map_eq_some_iff.mp h.ready.init
    have peer := fatal_has_peer parentAt root diff
    have allow : caller.process.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
      simp [ProcessId.requireNotGlobalInit, diff]
    rw [fatal_run_with_peer _ (same ▸ group) (same ▸ peer) allow] at run
    cases run
    rw [same]
    have initRow := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitCommit ProvableZdr.Gate.Proof.Procs.ExitGroupCall.initRows)
      off diff (ExitGroupCall.members h.facts.leaders found) p (.killed Signal.SIGSEGV true)
    have stored := KernelFrame.Stored.groupExit ctx.kernel caller.process p
      (.killed Signal.SIGSEGV true) (ctx.kernel.threadsInOrder caller.process)
    exact old.trans (.stored stored.spaces (by have files := congrArg KernelData.fileSystem stored.fields; exact files)
      ((privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.startExitOrigin)
        (fun _ t row => ⟨t, row, rfl⟩) _ _ _ _) stored.backing (fun held => held.of_row initRow.1))
  exact body clear ran

-- Follow the cleanup, image installation and release identified by ProcessExecComplete.
private theorem complete {base : KernelData} {ctx last : Context} {tid task entry child work out}
    (old : ExitStep base ctx.kernel) (parent : Pid1Held base)
    (h : HandlerState child ctx.kernel) (net : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) :
    ExitStep base last.kernel := by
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
    apply ExecCall.beforeCleanup h off found ph <;> rfl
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

  have tables3 : c3.kernel.spaces = ctx.kernel.spaces := by cases set; rfl
  have rows3 (id : Tid) : c3.kernel.task? id = (ctx.kernel.setTask tid' {task with threadOrder := 0}).task? id := by
    cases set
    rw [task?_setTask]
    simp only [KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
      Std.TreeMap.getElem?_erase,tid_compare_eq]
    split <;> rfl
  have first := set_child found off ({task with threadOrder := 0}) rfl
  have old3 : ExitStep base c3.kernel := by
    apply (old.trans first).trans
    apply ExitStep.stored (by cases set; rfl) (by cases set; rfl) _ (by cases set; rfl)
      (fun held => held.of_row (rows3 pid1))
    exact fun id t row => ⟨t, (rows3 id).symm.trans row, rfl⟩
  have edits := MemoryFrame.exitCleanup_edits start.1.facts.waits cleaned'
  have rows_of_stores {k u : KernelData} (m : MemoryFrame k u) : u.tasks = k.tasks := by cases m; rfl
  have old4 := old3.trans (c := c4.kernel)
    ⟨ParentReads.of_stores edits off (fun i sel => Option.some.inj (sel.symm.trans sel3)),
      storeEdits_keeps edits, fun held => held.of_row (by
        simp only [KernelData.task?, rows_of_stores (MemoryFrame.of_stores edits)]),
      fun plain => ChildReadsIO.stores_space0 plain edits⟩
  have old5 : ExitStep base c5.kernel := by
    rw [eq5]; exact old4.trans (set_child hit4 off clean rfl)
  cases work with
  | killed file _ => exact fatal h5 old5 sel5 row5 off ran
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed,c6,asked,ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact fatal (same6 ▸ h5) (same6 ▸ old5) (same6 ▸ sel5) (same6 ▸ row5) off ran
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
      have was := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExecComplete ProvableZdr.Gate.Proof.Procs.ExecCall.group_read) gotProc
      simp only [KernelData.currentProcess?,KernelData.currentTask?,sel6,Option.bind_some,row6] at was
      let sourceOfRelease {k : KernelData} {t : Task} {u events}
          (_ : k.releaseDepartedE [t] = .ok (u, events)) := k
      let built := sourceOfRelease released
      have hBuilt : HandlerState child built := by
        unfold built sourceOfRelease
        exact ExecCall.installed (same6 ▸ h5) off row6 ph was sel6 rfl rfl
          ⟨⟨rfl,rfl,id,id⟩,rfl,rfl⟩ rfl rfl rfl rfl rfl (Files.after_exec_actions {} _)
          _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have installed : ExitStep base built :=
        (show ExitStep base c6.kernel from same6 ▸ old5).trans
          (install_step off layout executable input choice file interpreter rfl rfl rfl rfl rfl)
      exact installed.trans (release_step hBuilt.noKvm (fun id sock hit => net5 id sock (same6 ▸ hit))
        (installed.held parent) released)
set_option maxHeartbeats 3200000 in
private theorem execute {base k : KernelData} {tid task raw entry child} (h : HandlerState child k) (old : ExitStep base k) (parent : Pid1Held base)
    (net : OnlyVsockSockets k) (current : k.current = some tid) (found : k.task? tid = some task)
    (phase : task.phase = .syscall entry) (off : tid ≠ pid1) :
    Outcomes (fun g => g = k) ((fun out k => ExecCall.Result child out k ∧ ExitStep base k)) (Execve.execute raw) := by
  let cleared := k.setTask tid (LinuxLemmas.Execve.limitCleared task)
  let refreshed := k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  have h1 : HandlerState child refreshed := h.setTask found _ (by
    obtain ⟨_,flag⟩ := row_rseq h.facts.tasks found
    change rowView (Rseq.scheduleRefresh task) = _
    unfold rowView Rseq.scheduleRefresh
    simp only [flag]; cases task.rseq <;> rfl) rfl rfl
  have h1L : HandlerState child cleared := h.setTask found _ rfl rfl rfl
  have refreshedKept : ExitStep base refreshed := old.trans (set_child found off _ rfl)
  have refreshedKeptL : ExitStep base cleared := old.trans (set_child found off _ rfl)
  have ret0 (v) : ∀ g, g = k → (fun out k => ExecCall.Result child out k ∧ ExitStep base k) (.returns v) g :=
    by
    rintro _ rfl
    exact ⟨.returns v h, old⟩
  have ret1 (v) : ∀ g, g = refreshed → (fun out k => ExecCall.Result child out k ∧ ExitStep base k) (.returns v) g :=
    by
    rintro _ rfl
    exact ⟨.returns v h1, refreshedKept⟩
  have retL (_ : task.credentials.processLimitFlag = .possible) (v) : ∀ g, g = cleared → (fun out k => ExecCall.Result child out k ∧ ExitStep base k) (.returns v) g :=
    by
    rintro _ rfl
    exact ⟨.returns v h1L, refreshedKeptL⟩
  have task0 : ∀ g, g = k → g.currentTask? = some task := by
    rintro g rfl; simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = refreshed → g.current = some tid := by rintro g rfl; exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = refreshed) ((fun out k => ExecCall.Result child out k ∧ ExitStep base k)) (Execve.complete work) := by
    intro ctx last out same run
    have row : refreshed.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      simp only [refreshed, task?_setTask, ite_true]
    have sk : OnlyVsockSockets ctx.kernel := by rw [same]; exact fun id sock hit => net id sock hit
    exact ⟨ExecCall.complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ h1) sk
      (current1 _ same) (same ▸ row) phase off run,
      complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ refreshedKept) parent (same ▸ h1) sk
        (current1 _ same) (same ▸ row) phase off run⟩
  have peersEmpty : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [ExitGroupCall.members h.facts.leaders found]; simp
  intro ctx last out start ran
  exact Outcomes.execute (T := fun out k => ExecCall.Result child out k ∧ ExitStep base k) (raw := raw) current found peersEmpty
    ret0 retL ret1 leaf start ran


/-- The successful handler dispatch includes every stack retry and its driver release. -/
private theorem dispatch {s : KernelState} {tid answers r} (mi : MachineInv s) (pk : PrefixData s.external)
    (call : KernelData.PendingSyscall s.external tid) (off : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ExitKept s.external r.kernel := by
  obtain ⟨child, facts⟩ := mi.procs
  obtain ⟨cur, row, phase⟩ := pendingSyscall_lookup call
  have held : Pid1Held s.external := by
    obtain ⟨t, found, _, alive, _⟩ := mi.pid1.pid1Process.task
    exact ⟨t, found, pk.bssValid.pid1Space t found, by simp [Task.holdsResources, alive]⟩
  have leader : call.task.process.leaderTid = tid := congrArg ProcessId.leaderTid (facts.leaders _ _ row)
  have noninit : call.task.process ≠ .namespaceInit := fun eq =>
    off (leader.symm.trans (congrArg ProcessId.leaderTid eq))
  rw [nr] at ran
  unfold Syscalls.execute at ran
  have which : catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) := rfl
  rw [which] at ran
  obtain ⟨last, run, eq⟩ := runOutcome_ok ran
  rw [eq]
  suffices frame : ExecCall.Result child r.outcome last.kernel ∧ ExitKept s.external last.kernel from frame.2
  apply (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExec ProvableZdr.Gate.Proof.Procs.ExecCall.driver)
    (Q := fun _ k => ExitKept s.external k) _ run
  intro out mid body
  refine stack_retries_with
    (S := fun k => Grows s.external k ∧ PrefixData k ∧ ExitKept s.external k)
    (Q := fun out k => ExecCall.Result child out k ∧ ExitKept s.external k)
    ⟨.refl, pk, .refl _ held⟩ ?_ ?_ body
  · rintro c id start count rem stack ⟨growth, pc, kept⟩ failed boundary
    have h := growth.induct_state (HandlerState.of_machine mi facts) (fun _ _ _ _ _ _ h => h.grow ..)
    have curr := growth.quiet.current.trans cur
    have here : c.kernel.task? tid = some call.task := by simpa only [KernelData.task?, growth.quiet.tasks] using row
    have alone (other : Tid) (t : Task) (found : c.kernel.task? other = some t)
        (same : t.process = call.task.process) : other = tid :=
      (congrArg ProcessId.leaderTid (h.facts.leaders other t found)).symm.trans ((congrArg ProcessId.leaderTid same).trans leader)
    have single := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec ProvableZdr.Gate.Proof.PrefixExitExec.execveBody_peer)
      (P := fun _ => True) (Engine.syscallArguments call.entry.context) h.ready curr here off noninit leader alone
    have valid := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec ProvableZdr.Gate.Proof.PrefixExitExec.ExecveBody.grew)
      single pc rfl curr failed
    exact ⟨growth.grow _ _ _ _ boundary, prefix_at_growth pc valid boundary,
      kept.grow valid boundary⟩
  · rintro c u val ⟨growth, pc, kept⟩ raw
    have h := growth.induct_state (HandlerState.of_machine mi facts) (fun _ _ _ _ _ _ h => h.grow ..)
    have sockets : OnlyVsockSockets c.kernel := growth.induct_state mi.sockets (by
      intro k id a n m _ safe
      unfold StackGrowth.grow; split <;> exact safe)
    have here : c.kernel.task? tid = some call.task := by simpa only [KernelData.task?, growth.quiet.tasks] using row
    obtain ⟨res, frame⟩ := execute h (.refl _) kept.held sockets (growth.quiet.current.trans cur) here phase off rfl raw
    exact ⟨res, kept.step frame⟩

/-- The catalog companion for the child exec row. -/
theorem execve_rowIso {h s w answers tid r} (call : KernelData.PendingSyscall s.external tid)
    (_inv : Invariant installed h s w) (mi : MachineInv s) (pk : PrefixData s.external)
    (off : tid ≠ pid1) (_pending : s.external.pendingSyscall? tid = some call)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [59])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (old : Isolated s.external) : Isolated r.kernel :=
  (dispatch mi pk call off (BitVec.eq_of_toNat_eq (List.mem_singleton.mp member)) ran).keeps.apply old

/-- Every readable PID 1 byte on an isolated page is preserved by a child exec. -/
theorem execve_readOn {h s w answers a b} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pk : PrefixData s.external) (read : Control.gateByte s a = some b)
    (readonly : ReadOnlyIsolatedAt s.external a) : HandlerReadOn [59] s answers a b := by
  intro tid r call off _ member ran
  have kept := dispatch mi pk call off (BitVec.eq_of_toNat_eq (List.mem_singleton.mp member)) ran
  obtain ⟨t', row', zero', _⟩ := kept.held
  obtain ⟨t, row, _⟩ := mi.pid1.pid1Process.task
  apply kept.reads.readable (u := {s with external := r.kernel}) inv mi pk.bssValid _ read readonly
  change (r.kernel.task? pid1).map Task.space = (s.external.task? pid1).map Task.space
  rw [row', row]
  exact congrArg some (zero'.trans (pk.bssValid.pid1Space t row).symm)

end ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExecRead
