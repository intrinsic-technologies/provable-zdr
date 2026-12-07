import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubExec
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ExecLive
import ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA

/-! # The child's exec keeps its group live (`ExecKeep`)

An exec that returns `.executes` is the install branch of `Execve.complete`: the caller keeps its
signal state, exit work and group, has no rseq refresh pending, and its group keeps its committed
exit. A loader death is `Exit.fatal`, which returns `.exits`. With no signal pending, the return to
user mode delivers nothing, so after the step the group has no exit and, by `Rows`, no leader
status.

The walk is a copy of `PubExec.lean`'s private `complete`/`execute` (themselves copies of
`MaskSteps.Exec`), with a second conclusion `out = .exits ∨ Calm`. `departed` is a copy of
`MaskSteps.releaseDeparted` (`MasksDeparted.lean`) that also keeps the selected task. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.ExecKeepProof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk Execs
open ProvableZdr.Gate.Proof.Frame.Publication ProvableZdr.Gate.Proof.KfSigkill Released

/-- After the exec: `tid` is selected, its task keeps `task`'s pending flag, exit work and group
with no rseq refresh pending, and its group keeps its committed exit from `base`. -/
def Calm (base : KernelData) (tid : Tid) (task : Task) (k : KernelData) : Prop :=
  k.current = some tid ∧
  (∃ x, k.task? tid = some x ∧ x.signalPending = task.signalPending ∧ x.rseqNotify = false ∧
    x.exitWork = task.exitWork ∧ x.process = task.process) ∧
  (k.process? task.process).map Process.groupExit = (base.process? task.process).map Process.groupExit

private structure Tables (k u : KernelData) : Prop where
  tasks : u.tasks = k.tasks
  groups : u.processes = k.processes
  current : u.current = k.current
  sockets : OnlyVsockSockets u

private theorem Tables.next {k g u : KernelData} (h : Tables k g) (tasks : u.tasks = g.tasks)
    (procs : u.processes = g.processes) (cur : u.current = g.current) (net : u.sockets = g.sockets) :
    Tables k u :=
  ⟨tasks.trans h.tasks, procs.trans h.groups, cur.trans h.current,
    fun id t hit => h.sockets id t (by simpa only [KernelData.socket?, net] using hit)⟩

private theorem releasePure {base} (g : KernelData) (file) (h : Tables base g) :
    Tables base (g.releaseOpenFile file) :=
  ⟨(Quiet.releaseOpenFile_quiet g file).tasks.trans h.tasks,
    (Quiet.releaseOpenFile_quiet g file).processes.trans h.groups,
    (Quiet.releaseOpenFile_quiet g file).current.trans h.current,
    (Files.release_file_survivors g file).protocols h.sockets⟩

/-- Copy of `MaskSteps.releaseDeparted` that also keeps the selected task. -/
theorem departed {k u : KernelData} {task es} (sockets : OnlyVsockSockets k)
    (ran : k.releaseDepartedE [task] = .ok (u, es)) :
    u.tasks = k.tasks ∧ u.processes = k.processes ∧ u.current = k.current := by
  have after : Tables k u := KernelData.releaseDeparted_one_rec (Tables k) ⟨rfl,rfl,rfl,sockets⟩
    (fun _ _ _ _ h _ _ _ => h.next rfl rfl rfl rfl) (fun g file h => releasePure g file h)
    (fun _ _ h => h.next rfl rfl rfl rfl) (fun _ _ h => h.next rfl rfl rfl rfl)
    (KernelData.releaseDepartedE_ok ran).1
  exact ⟨after.tasks, after.groups, after.current⟩

abbrev ExecState (base k : KernelData) := Rows base k ∧ GateWaits k

private theorem before_cleanup {base k u : KernelData} {tid : Tid} {task : Task} {entry}
    (h : ExecState base k) (found : k.task? tid = some task) (phase : task.phase = .syscall entry)
    (tasks : u.tasks = (k.tasks.erase tid).insert tid {task with threadOrder := 0})
    (groups : u.processes = k.processes) :
    ExecState base u ∧ u.task? tid = some {task with threadOrder := 0} := by
  have lookup (id : Tid) : u.task? id = if tid = id then some {task with threadOrder := 0} else k.task? id := by
    simp only [KernelData.task?,tasks,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
      Std.TreeMap.getElem?_erase,tid_compare_eq]
    split <;> rfl
  refine ⟨⟨?_, ?_⟩, by simp only [lookup,ite_true]⟩
  · apply h.1.of_views
    · intro id
      rw [lookup]
      split
      · subst id; simp [found]
      · rfl
    · exact fun q p hit => ⟨p, by simpa only [KernelData.process?, groups] using hit, rfl, rfl⟩
  · intro id t e w hit ph
    rw [lookup] at hit
    split at hit
    · subst id; cases hit; change task.phase = _ at ph; rw [phase] at ph; cases ph
    · exact h.2 _ _ _ _ hit ph

private theorem fatal_exits {ctx last : Context} {file : FileId} {out : Outcome} {tid : Tid}
    {cur : Task} (ready : Files.DeliveryReady ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some cur)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out, last)) : out = .exits := by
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
  have kept : ScheduleRows.Kept ctx.kernel (ctx.kernel.clearUnkillable cur.process) := by
    unfold KernelData.clearUnkillable
    split
    · exact (privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.modify_group) _ _ _ (fun _ => rfl)
    · exact .refl _
  exact (AvoidRel.exit_fatal (P := fun _ => True) ((privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows
    ProvableZdr.Gate.Proof.ScheduleRows.Kept.ready) kept ready) ran).2.2.2

private theorem group_read {c l : Context} {p : Process} (ran : getProcess.run c = .ok (p,l)) :
    c.kernel.currentProcess? = some p := by
  unfold getProcess at ran
  have ran := Transfers.run_get_bind ran
  split at ran
  · cases ran; assumption
  · contradiction

set_option maxHeartbeats 3200000 in
private theorem complete {base : KernelData} {ctx last : Context} {work : PendingExec} {out : Outcome} {tid : Tid} {task : Task} {entry}
    (h : ExecState base ctx.kernel) (ready : Files.DeliveryReady ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (phase : task.phase = .syscall entry) (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) :
    out = .exits ∨ Calm ctx.kernel tid task last.kernel := by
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

  let k := ctx.kernel.modifyProcess task.process fun p => {p with exitedLeader := none, signalTarget := none}
  have mk : ExecState base k := ⟨rows_modifyProcess h.1 task.process
    (fun p => {p with exitedLeader := none, signalTarget := none}) (fun _ => ⟨rfl, rfl⟩), h.2.of_tasks rfl⟩
  have start {c : Context} (tasks : c.kernel.tasks = (k.tasks.erase tid).insert tid {task with threadOrder := 0})
      (groups : c.kernel.processes = k.processes) (selected : c.kernel.current = some tid)
      (run : (Exit.cleanup tid task (Exit.mmShared c.kernel tid task)).run c = .ok ((),c4)) :
      Rows base c4.kernel ∧ c4.kernel.current = some tid ∧ c4.kernel.task? tid = some {task with threadOrder := 0} ∧
        c4.kernel.processes = k.processes := by
    obtain ⟨rows,atTid⟩ := before_cleanup mk (show k.task? tid = some task from found) phase tasks groups
    have frame := Procs.MemoryFrame.exitCleanup rows.2 run
    have eqs {v : KernelData} (frame : Procs.MemoryFrame c.kernel v) :
        v.current = some tid ∧ v.task? tid = some {task with threadOrder := 0} ∧ v.processes = k.processes := by
      cases frame; exact ⟨selected,atTid,groups⟩
    exact ⟨Pub.memory rows.1 frame,eqs frame⟩
  obtain ⟨m4,current4,row4,procs4⟩ := start rfl rfl rfl cleaned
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

  obtain rfl : tid' = tid := Option.some.inj (cur4.symm.trans current4)
  obtain rfl : task4 = {task with threadOrder := 0} := Option.some.inj (found4.symm.trans row4)
  have m5 : Rows base c5.kernel := by
    rw [kernel5]
    exact m4.set found4 _ rfl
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
      some (Rseq.clear {{task with threadOrder := 0} with robustHead := 0, clearChildTid := 0}) := by
    rw [kernel5, task?_setTask, if_pos rfl]
  have ready5 := at5.ready ready
  cases work with
  | killed file _ => exact .inl (fatal_exits ready5 current5 found5 ran)
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed, c6, asked, ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact .inl (fatal_exits (same6 ▸ ready5) (same6 ▸ current5) (same6 ▸ found5) ran)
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
      obtain ⟨uc10,c10,liftedc10,ran⟩ := run_bind_ok ran
      have released := KernelData.releaseDepartedE_of_ok (run_liftM_gap_ok liftedc10).1
      obtain ⟨_,c10',setRunc10,tailc10⟩ := run_bind_ok ran
      rw [setReleased_run] at setRunc10
      cases setRunc10
      cases tailc10

      have socks6 : OnlyVsockSockets c6.kernel := same6 ▸ socks5
      have row6 := same6 ▸ found5
      have sel6 := same6 ▸ current5
      have task9 := isCurrent9
      rw [same8] at task9
      simp only [KernelData.currentTask?,sel6,Option.bind_some,row6,Option.some.injEq] at task9
      subst cur9
      have process := group_read gotProc
      simp only [KernelData.currentProcess?,KernelData.currentTask?,sel6,Option.bind_some,row6] at process
      have procs5 : c5.kernel.processes = k.processes := by rw [kernel5]; exact procs4
      have procs6 : c6.kernel.processes = k.processes := same6 ▸ procs5
      have post {b u : KernelData} {es} {new : Task} {group : Process}
          (tasks : b.tasks = c6.kernel.tasks.insert tid' new)
          (groups : b.processes = c6.kernel.processes.insert task.process group)
          (cur : b.current = c6.kernel.current)
          (pend : new.signalPending = task.signalPending) (note : new.rseqNotify = false)
          (work : new.exitWork = task.exitWork) (step : new.process = task.process)
          (rel : proc.groupExit = group.groupExit)
          (socks : OnlyVsockSockets b)
          (run : b.releaseDepartedE [task] = .ok (u,es)) : Calm ctx.kernel tid' task u := by
        obtain ⟨ts, gs, cs⟩ := departed socks run
        refine ⟨cs.trans (cur.trans sel6), ⟨new, ?_, pend, note, work, step⟩, ?_⟩
        · simp only [KernelData.task?, ts, tasks, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
        · have here : u.process? task.process = some group := by
            simp only [KernelData.process?, gs, groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
          have atK : (ctx.kernel.modifyProcess task.process
              (fun p => {p with exitedLeader := none, signalTarget := none})).process? task.process = some proc := by
            rw [show (ctx.kernel.modifyProcess task.process
                (fun p => {p with exitedLeader := none, signalTarget := none})).process? task.process =
                c6.kernel.process? task.process by simp only [KernelData.process?, procs6]; rfl]
            exact process
          rw [SigStep.process?_modifyProcess', if_pos rfl] at atK
          obtain ⟨p0, at0, back⟩ := Option.map_eq_some_iff.mp atK
          rw [here, at0]
          simp only [Option.map_some, Option.some.injEq]
          rw [← rel, ← back]
      refine .inr ?_
      apply post (run := released)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · simp only [Task.exitWork, phase]
      · rfl
      · rfl
      · exact fun id sock hit => socks6 id sock hit


set_option maxHeartbeats 3200000 in
private theorem execute {base k0 : KernelData} {tid : Tid} {task : Task} {raw : RawArguments} {entry}
    (m : ExecState base k0) (ready : Files.DeliveryReady k0) (sockets : OnlyVsockSockets k0)
    (current : k0.current = some tid) (found : k0.task? tid = some task)
    (phase : task.phase = .syscall entry) (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid) :
    Outcomes (fun g => g = k0) (fun out g => (∃ e sp, out = .executes e sp) → Calm k0 tid task g)
      (Execve.execute raw) := by
  have m1 : ExecState base (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
    ⟨m.1.set found _ rfl,
      m.2.setTask tid _ (fun e w ph => m.2 _ _ e w found ph)⟩
  have ready1 : Files.DeliveryReady (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) := by
    refine ⟨ready.root, ?_,ready.actions⟩
    rw [task?_setTask,ite_eq_right child]
    exact ready.init
  have currentTask0 : ∀ g, g = k0 → g.currentTask? = some task := by
    rintro g rfl
    simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → g.current = some tid := by
    rintro g rfl
    exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (fun out g => (∃ e sp, out = .executes e sp) → Calm k0 tid task g) (Execve.complete work) := by
    intro ctx last out eq1 ran
    have found1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      rw [task?_setTask,ite_eq_left rfl]
    rcases complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (eq1 ▸ m1) (eq1 ▸ ready1) (by rw [eq1]; exact fun id sock hit => sockets id sock hit)
      (by rw [eq1]; exact current) (eq1 ▸ found1) phase child leader ran with exits | calm
    · rintro ⟨_, _, hit⟩
      rw [exits] at hit
      cases hit
    · intro _
      rw [eq1] at calm
      obtain ⟨cur, ⟨x, at_, pend, note, work, grp⟩, procs⟩ := calm
      exact ⟨cur, ⟨x, at_, pend, note, work, grp⟩, procs⟩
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
  -- A return is never an `.executes`, so the three return arms hold vacuously.
  intro ctx last out start ran
  exact Outcomes.execute (T := fun out g => (∃ e sp, out = .executes e sp) → Calm k0 tid task g)
    (raw := raw) current found peersEmpty (fun _ _ _ ⟨_, _, hit⟩ => by cases hit)
    (fun _ _ _ _ ⟨_, _, hit⟩ => by cases hit) (fun _ _ _ ⟨_, _, hit⟩ => by cases hit) leaf start ran


/-- `Walk.dispatch_rel` (`KernelFrame/Dispatch.lean`) with a conclusion that reads the outcome, copied. -/
private theorem dispatch_out {Q : Outcome → KernelData → Prop} {k : KernelData} {nr : BitVec 64}
    {raw answers cpu result} {handler : Handler}
    (which : catalog.lookup nr = some handler)
    (footprint : ∀ {last out},
      (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      Q out last.kernel)
    (quiet : ∀ {out mid u}, Q out mid → Quiet mid u → Q out u)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    Q result.outcome result.kernel := by
  unfold Syscalls.execute at done
  rw [which] at done
  unfold runOutcome at done
  dsimp only at done
  cases eq : (withDriverReleaseOnReturn (handler raw)).run
      { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    have shape : result.kernel = ctx.kernel ∧ result.outcome = out := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first
          | cases done
          | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
      · cases done; exact ⟨rfl, rfl⟩
    rw [shape.1, shape.2]
    unfold withDriverReleaseOnReturn at eq
    obtain ⟨inner, mid, bodyRan, rest⟩ := run_bind_ok eq
    have held := footprint bodyRan
    dsimp only at rest
    split at rest
    · obtain ⟨caller, c1, got, rest1⟩ := run_bind_ok rest
      obtain ⟨same, _⟩ := run_getCurrentTask got
      subst same
      obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok rest1
      cases tail
      exact quiet held (ProvableZdr.Gate.Proof.Resume.Quiets.driver _ sweep)
    · cases rest
      exact held

/-- An accepted child `execve` that returns `.executes` leaves the caller selected and calm
(`Calm`), from the kernel before the call. -/
theorem execve_calm {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t) (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    (∃ e sp, r.outcome = .executes e sp) → Calm s.external t call.task r.kernel := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : t ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  obtain ⟨_, alone, init, initFound, holds, differs, apart⟩ := ChildCases.childApart mi found child
  obtain ⟨index, facts⟩ := mi.procs
  have leader : call.task.process.leaderTid = t := by rw [facts.leaders t call.task found]; rfl
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  rw [number] at ran
  refine dispatch_out (Q := fun out g => (∃ e sp, out = .executes e sp) → Calm s.external t call.task g)
    (handler := fun raw => growingStacks (Execve.execute raw)) rfl ?_ ?_ ran
  · intro last out body
    refine retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
      (Q := fun out g => (∃ e sp, out = .executes e sp) → Calm s.external t call.task g)
      ?_ ?_ ⟨.refl _,mi.sockets⟩ body
    · intro g id start count perm kind held
      refine ⟨held.1.trans (Quiet.grow g id start count perm kind), ?_⟩
      unfold StackGrowth.grow
      split <;> exact held.2
    · intro ctx last v held run
      obtain ⟨quiet,sockets⟩ := held
      have lookup (x : Tid) : ctx.kernel.task? x = s.external.task? x := by
        simp only [KernelData.task?,quiet.tasks]
      have calm := execute (base := s.external)
        ⟨(Rows.initial mi).tables quiet.tasks quiet.processes, facts.waits.of_tasks quiet.tasks⟩
        ((Handled.of_quiet quiet).ready ready) sockets (quiet.current.trans current) ((lookup t).trans found)
        phase child leader (by
          intro other t' got same
          rcases alone other t' ((lookup other).symm.trans got) with mine | isInit
          · exact mine
          · subst isInit
            obtain rfl := Option.some.inj (initFound.symm.trans ((lookup _).symm.trans got))
            exact (apart same).elim) rfl run
      intro ex
      obtain ⟨c, row, procs⟩ := calm ex
      refine ⟨c, row, procs.trans ?_⟩
      simp only [KernelData.process?, quiet.processes]
  · intro out mid u held q ex
    obtain ⟨c, ⟨x, at_, rest⟩, procs⟩ := held ex
    refine ⟨q.current.trans c, ⟨x, ?_, rest⟩, ?_⟩
    · simpa only [KernelData.task?, q.tasks] using at_
    · rw [← procs]; simp only [KernelData.process?, q.processes]

end ProvableZdr.Gate.Proof.KfSigkill.ExecKeepProof

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs ProvableZdr.Gate.Proof.Frame.Publication

/-- **ExecKeep.** The pending call is the child's `execve` (`ChildTrack.pending_at_exec`); its
handler returned `.executes`, so the caller is calm after it (`execve_calm`). With no signal
pending the return delivers nothing (`exec_return`): the group keeps its uncommitted exit, and
`Rows` (`execve_pub`) keeps its leader status unset. -/
theorem execKeep : ExecKeep := by
  intro h s w answers u es tid inv mi step hit noExit quiet
  obtain ⟨call, pending, number, child, _⟩ := Extra.ChildTrack.pending_at_exec mi hit
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have notExec := KernelFrame.noExecPhase mi found
  obtain ⟨r0, ran0, e0, sp0, out0⟩ : ∃ r, Syscalls.execute s.external 59
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r ∧
      ∃ e sp, r.outcome = .executes e sp := by
    simp [executed, current, found, notExec, pending, number] at hit
    split at hit
    · rename_i result eq
      refine ⟨result, eq, ?_⟩
      split at hit
      · rename_i e sp hout
        exact ⟨e, sp, hout⟩
      · cases hit
    · cases hit
  rcases reply_cases mi.seccomp step with ⟨none, _⟩ | ⟨t, cur, branch⟩
  · rw [current] at none; cases none
  obtain rfl : tid = t := Option.some.inj (current.symm.trans cur)
  rcases branch with ⟨call', r, pending', ran, done⟩ | ⟨task, work, r, found', ph, _, _⟩ |
      ⟨task, r, found', ph, _, _⟩ | ⟨task, ctx, addr, res, found', ph, _, _⟩
  · obtain rfl : call = call' := Option.some.inj (pending.symm.trans pending')
    rw [number] at ran
    obtain rfl : r = r0 := Except.ok.inj (ran.symm.trans ran0)
    have ran59 : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r := by
      rw [number]; exact ran
    obtain ⟨cur1, ⟨x, at1, pend, note, _, grp⟩, procs⟩ := ExecKeepProof.execve_calm inv mi call number ran59 ⟨e0, sp0, out0⟩
    have pend0 := quiet call.task found
    have ret := exec_return out0 cur1 (by simp [at1, pend, pend0]) (by simp [at1, note]) done
    have ext : u.external = r.kernel := by rw [ret.1]; rfl
    obtain ⟨index, facts⟩ := mi.procs
    have grp0 : call.task.process = tid.toProcessId := facts.leaders tid call.task found
    have rows : Rows s.external r.kernel := execve_pub inv mi (Rows.initial mi) call number ran59
    obtain ⟨p0, at0⟩ : ∃ p0, s.external.process? call.task.process = some p0 := by
      have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp facts.tasks).2 (tid, call.task)
        (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
      simp only [Bool.and_eq_true] at row
      have alive := row.1.1.1.1.1.2
      change (s.external.process? call.task.process).any (·.exitStatus.isNone) = true at alive
      cases hp : s.external.process? call.task.process with
      | none => rw [hp] at alive; cases alive
      | some p0 => exact ⟨p0, rfl⟩
    obtain ⟨p, atR, gsame⟩ : ∃ p, r.kernel.process? call.task.process = some p ∧
        p.groupExit = p0.groupExit := by
      rw [at0] at procs
      obtain ⟨p, a, b⟩ := Option.map_eq_some_iff.mp procs
      exact ⟨p, a, b⟩
    have ge : p0.groupExit = none := by
      simpa only [groupExitOf, ← grp0, at0, Option.bind_some] using noExit
    have le : p.leaderExitStatus = none := rows.live tid x p at1 (grp ▸ atR)
    unfold Extra.EngineReplay.Unkilled
    rw [ext, ← grp0, atR]
    have ex := Procs.exit_isNone p
    simp [gsame, ge, le, ex]
  · rw [found] at found'; cases found'; rw [phase] at ph; cases ph
  · rw [found] at found'; cases found'; rw [phase] at ph; cases ph
  · rw [found] at found'; cases found'; rw [phase] at ph; cases ph

end ProvableZdr.Gate.Proof.KfSigkill
