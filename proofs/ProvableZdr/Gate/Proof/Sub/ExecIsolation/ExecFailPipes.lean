import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecReply
import ProvableZdr.Gate.Proof.MachineProcsGroupExit

/-!
# The pipe table across a reply to `execve` that does not start the image

`exec_fail_pipes`: a reply to the gate child's `execve` whose outcome is not `.executes` keeps the
pipe table. The walk is the one of `exec_reply_frame` (`ExecReply.lean`), with the pipe table as
the kept relation:

* before the commit `Execve.execute` only reads, apart from one rseq flag on the caller;
* a commit that fails runs the caller's cleanup (stores to user memory) and `Exit.fatal`, which
  only queues the group's exit while PID 1, in another group, lives;
* a stack-growth retry maps pages, and the driver sweep after a returning call releases KVM
  objects (descriptions, IRQFD counters, VM rows and pages).

None of these writes a pipe.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Execs

namespace ExecFail

/-! ## Exit -/

theorem retarget_pipes (k : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64) :
    (k.retargetSignals tid task mask).pipes = k.pipes :=
  Procs.retarget_invariant (fun v => v.pipes = k.pipes) (fun _ _ h => h) k tid task mask rfl

theorem begin_pipes (k : KernelData) (tid : Tid) (task : Task) (status : ExitStatus) (pf : Bool) :
    (Exit.beginThread k tid task status pf).pipes = k.pipes := by
  unfold Exit.beginThread
  have first := retarget_pipes k tid task (~~~task.blockedSignals)
  try simp only [Id.run]
  try dsimp only
  repeat' split
  all_goals first | rfl | exact first

theorem commit_pipes {ctx last : Context} {pid : ProcessId} {status : ExitStatus} {members}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx =
      .ok (members, last)) : last.kernel.pipes = ctx.kernel.pipes := by
  have fold (k : KernelData) (threads : List (Tid × Task)) (st : ExitStatus) :
      (threads.foldl (fun k (id, t) => Exit.beginThread k id t st false) k).pipes = k.pipes := by
    induction threads generalizing k with
    | nil => rfl
    | cons p tail ih => exact (ih _).trans (begin_pipes _ _ _ _ _)
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases p : ctx.kernel.process? pid with
  | none => rw [p] at ran; contradiction
  | some g => rw [p] at ran; cases ran; apply fold

/-- With a task of another group present, a fatal exit only queues the group's exit. -/
theorem fatal_pipes {ctx last : Context} {pid : ProcessId} {peer : Tid} {t : Task}
    {status : ExitStatus} {value : Outcome}
    (found : ctx.kernel.task? peer = some t) (other : t.process ≠ pid)
    (ran : (Exit.fatal pid status).run ctx = .ok (value, last)) :
    last.kernel.pipes = ctx.kernel.pipes := by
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
      have frame := commit_pipes commit
      have less := ChildKept.fewer_threads found other
      have noFast : (members.length == mid.kernel.tasks.size) = false := by
        rw [(ChildKept.commit_group commit).1, ChildKept.commit_count commit]
        exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less)
      rw [commit] at ran
      dsimp only [Bind.bind, Except.bind] at ran
      simp only [noFast, Bool.false_and, Bool.false_eq_true, ite_false] at ran
      cases ran
      exact frame

/-- A loader failure past the point of no return, with PID 1 in another group. -/
theorem exec_fatal_pipes {ctx last : Context} {file : FileId} {out : Outcome} {tid : Tid}
    {cur init : Task} (current : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some cur) (initFound : ctx.kernel.task? pid1 = some init)
    (apart : init.process ≠ cur.process)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out, last)) : last.kernel.pipes = ctx.kernel.pipes := by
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
  have peer : (ctx.kernel.clearUnkillable cur.process).task? pid1 = some init := by
    unfold KernelData.clearUnkillable
    split <;> exact initFound
  have step : (ctx.kernel.clearUnkillable cur.process).pipes = ctx.kernel.pipes := by
    unfold KernelData.clearUnkillable
    split <;> rfl
  exact (fatal_pipes peer apart ran).trans step

theorem memory_pipes {k u : KernelData} (frame : Procs.MemoryFrame k u) : u.pipes = k.pipes := by
  cases frame
  rfl

set_option maxHeartbeats 1600000 in
/-- `Execve.complete` by the leader of a group other than PID 1's: unless it starts the new
image, the pipe table is as before. -/
theorem complete_pipes {ctx last : Context} {work : PendingExec} {out : Outcome} {tid : Tid}
    {task init : Task} (waits : GateWaits ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (initFound : ctx.kernel.task? pid1 = some init) (apart : init.process ≠ task.process)
    (ran : (Execve.complete work).run ctx = .ok (out, last))
    (stays : ∀ ip sp, out ≠ .executes ip sp) : last.kernel.pipes = ctx.kernel.pipes := by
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
  have at4' := memory_pipes (Procs.MemoryFrame.of_stores edits)
  have at4 : c4.kernel.pipes = ctx.kernel.pipes := at4'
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
  have at5 : c5.kernel.pipes = ctx.kernel.pipes := by
    rw [kernel5]
    exact at4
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
    exact (exec_fatal_pipes current5 found5 initFound5 apart5 ran).trans at5
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed, c6, asked, ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      have died := exec_fatal_pipes (same6 ▸ current5) (same6 ▸ found5) (same6 ▸ initFound5)
        apart5 ran
      rw [same6] at died
      exact died.trans at5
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

/-- What a run of `execve` from the kernel `k` leaves: unless the new image starts, the pipe
table of `k`. -/
def PipesPost (k : KernelData) (out : Outcome) (g : KernelData) : Prop :=
  (∀ ip sp, out ≠ .executes ip sp) → g.pipes = k.pipes

set_option maxHeartbeats 3200000 in
/-- `execve` by the lone gate child, from the kernel `k0` the handler starts in. -/
theorem execute_pipes {k0 : KernelData} {tid : Tid} {task init : Task} {raw : RawArguments}
    (waits : GateWaits k0) (current : k0.current = some tid)
    (found : k0.task? tid = some task) (child : tid ≠ pid1)
    (leader : task.process.leaderTid = tid)
    (alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid)
    (initFound : k0.task? pid1 = some init) (apart : init.process ≠ task.process) :
    Outcomes (fun g => g = k0) (PipesPost k0) (Execve.execute raw) := by
  let cleared := k0.setTask tid (LinuxLemmas.Execve.limitCleared task)
  have elsewhere (other : Tid) (ne : other ≠ tid) :
      (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? other = k0.task? other := by
    rw [task?_setTask, ite_eq_right (fun eq => ne eq.symm)]
  have ret0 : ∀ value g, g = k0 → PipesPost k0 (.returns value) g := by
    rintro value g rfl
    exact fun _ => rfl
  have ret1 : ∀ value g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) →
      PipesPost k0 (.returns value) g := by
    rintro value g rfl
    exact fun _ => rfl
  have retL (_ : task.credentials.processLimitFlag = .possible) : ∀ value g, g = cleared →
      PipesPost k0 (.returns value) g := by
    rintro value g rfl
    exact fun _ => rfl
  have currentTask0 : ∀ g, g = k0 → g.currentTask? = some task := by
    rintro g rfl
    simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → g.current = some tid := by
    rintro g rfl
    exact current
  have leaf : ∀ work, Outcomes (fun g => g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (PipesPost k0) (Execve.complete work) := by
    intro work ctx last out at1 ran stays
    have eq1 : ctx.kernel = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := at1
    have found1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? tid =
        some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by rw [task?_setTask, ite_eq_left rfl]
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
    have kept := complete_pipes (ctx := ctx) (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (init := init)
      (by rw [eq1]; exact waits1) (by rw [eq1]; exact current) (by rw [eq1]; exact found1)
      child leader (by rw [eq1]; exact initFound1) apart ran stays
    rw [eq1] at kept
    exact kept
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
  exact Outcomes.execute (T := PipesPost k0) (raw := raw) current found peersEmpty ret0 retL ret1 leaf
    start ran

/-! ## The dispatch -/

theorem grow_pipes (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    (StackGrowth.grow k id start count permissions kind).pipes = k.pipes := by
  unfold StackGrowth.grow
  split <;> rfl

theorem irq_pipes (k : KernelData) (vm : KvmVmId) : (k.releaseKvmVmIrqfds vm).pipes = k.pipes := by
  have counter (u : KernelData) (fd : OpenFileId) : (u.consumeEventfdCounter fd).2.pipes = u.pipes := by
    unfold KernelData.consumeEventfdCounter
    repeat first | rfl | split
  unfold KernelData.releaseKvmVmIrqfds
  split
  · rfl
  · apply List.foldlRecOn (motive := fun u : KernelData => u.pipes = k.pipes) _ _ rfl
    intro u before reg _
    dsimp only
    split <;> exact (counter u reg.openFileId).trans before

theorem releaseKvm_pipes (k : KernelData) (space : AddressSpaceId) («slots» : KvmVmId → Bool) :
    (k.releaseKvm space «slots»).pipes = k.pipes := by
  have files : k.releaseKvmFiles.pipes = k.pipes := by
    unfold KernelData.releaseKvmFiles
    apply List.foldlRecOn (motive := fun u : KernelData => u.pipes = k.pipes) _ _ rfl
    rintro u prior ⟨id, f⟩ _
    dsimp only
    repeat first
      | exact prior
      | exact (irq_pipes u _).trans prior
      | split
  unfold KernelData.releaseKvm
  apply List.foldlRecOn (motive := fun u : KernelData => u.pipes = k.pipes) _ _ files
  rintro u prior ⟨id, vm⟩ _
  dsimp only
  split
  · exact prior
  · unfold KernelData.destroyKvmVm
    repeat first | exact prior | split

theorem driver_pipes (space : AddressSpaceId) {ctx last : Context} {v : Unit}
    (ran : (Driver.releaseUnheld space).run ctx = .ok (v, last)) :
    last.kernel.pipes = ctx.kernel.pipes := by
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  obtain ⟨failed, mid, loop, tail⟩ := run_bind_ok ran
  have _same := Resume.Reads.loop _ _ _ (fun id acc => by
    unfold Kvm.ApicSlotDeletion.read
    repeat' first | with_reducible exact Reads.succeeds _ | reads_step) loop
  cases tail
  exact releaseKvm_pipes _ _ _

/-- The driver release after a handler keeps the outcome and the pipe table. -/
theorem driver_pipes_shape {op : SysM Outcome} {ctx last : Context} {out : Outcome}
    (ran : (withDriverReleaseOnReturn op).run ctx = .ok (out, last)) :
    ∃ mid, op.run ctx = .ok (out, mid) ∧ last.kernel.pipes = mid.kernel.pipes := by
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
    exact ⟨_, step, driver_pipes _ sweep⟩
  | executes ip sp => cases tail; exact ⟨_, step, rfl⟩
  | exits => cases tail; exact ⟨_, step, rfl⟩
  | blocked => cases tail; exact ⟨_, step, rfl⟩
  | restores c f => cases tail; exact ⟨_, step, rfl⟩

/-- A reply to the gate child's `execve` that does not start the new image keeps the pipe
table. -/
theorem exec_fail_pipes {s : KernelState} {answers : List Syscalls.Answer} {t : Tid}
    {r : Syscalls.Result} (call : KernelData.PendingSyscall s.external t) (mi : MachineInv s)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (stays : ∀ ip sp, r.outcome ≠ .executes ip sp) : r.kernel.pipes = s.external.pipes := by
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
  obtain ⟨mid, body, tail⟩ := driver_pipes_shape run
  have post : PipesPost s.external r.outcome mid.kernel :=
    Walk.retry_exit (P := fun g => Quiet s.external g ∧ g.pipes = s.external.pipes)
      (Q := fun out g => PipesPost s.external out g)
      (fun g id start count permissions kind held =>
        ⟨held.1.trans (Quiet.grow g id start count permissions kind),
          (grow_pipes g id start count permissions kind).trans held.2⟩)
      (fun {ctx l v} held stage => by
        obtain ⟨quiet, pipes⟩ := held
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
        have inner : PipesPost ctx.kernel v l.kernel :=
          execute_pipes (init := init) (facts.waits.of_tasks quiet.tasks)
            (quiet.current.trans current) ((lookup t).trans found) child leader alone
            ((lookup _).trans initFound) apart rfl stage
        exact fun stays => (inner stays).trans pipes)
      ⟨.refl _, rfl⟩ body
  exact tail.trans (post stays)

end ExecFail

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
