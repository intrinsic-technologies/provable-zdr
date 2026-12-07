import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSigCalls
import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveExec
import ProvableZdr.Gate.Proof.Files.WeightsWriteTasks
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! G5, a child's `execve`: init's signal table stays empty.

The walk is `Survive.execve`'s. A refusal keeps the caller's row. A completion retires the
caller's old image (`Exit.cleanup`, a memory edit), then either installs the new image, which
rewrites only the caller's group row (not init's: the caller is a child, the leader of its own
group), or kills the caller's group (`Execve.fatal`), which only marks rows. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.InitSig
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk Execs

private theorem fatal {c last : Context} {pid status value} (ready : Files.DeliveryReady c.kernel)
    (m : InitEmpty c.kernel) (ran : (Exit.fatal pid status).run c = .ok (value,last)) : InitEmpty last.kernel := by
  by_cases init : pid = .namespaceInit
  · subst pid
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ready.root] at ran
    contradiction
  have ok : pid.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,init]
  cases group : c.kernel.process? pid with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
      StateT.run_pure, Files.commit_group_eq, group] at ran
    contradiction
  | some proc =>
    obtain ⟨t, hit, identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads hit (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer status group (Nat.ne_of_lt peer) ok] at ran
    cases ran
    exact Keeps.of_rows (ScheduleRows.group_exit ..) m

private theorem execFatal {ctx last : Context} {file : FileId} {out : Outcome} {tid : Tid}
    {cur : Task} (m : InitEmpty ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some cur)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out, last)) : InitEmpty last.kernel := by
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
  have cleared : ScheduleRows.Kept ctx.kernel (ctx.kernel.clearUnkillable cur.process) := by
    unfold KernelData.clearUnkillable
    split
    · exact (privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.modify_group) _ _ _ (fun _ => rfl)
    · exact .refl _
  exact fatal
    ((privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.Kept.ready) cleared ready)
    (Keeps.of_rows cleared m) ran

set_option maxHeartbeats 3200000 in
private theorem execComplete {ctx last : Context} {work : PendingExec} {out : Outcome}
    {tid : Tid} {task : Task} {entry}
    (m : InitEmpty ctx.kernel) (waits : GateWaits ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (phase : task.phase = .syscall entry) (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) : InitEmpty last.kernel := by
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
  have start {c : Context} (tasks : c.kernel.tasks = (k.tasks.erase tid).insert tid {task with threadOrder := 0})
      (groups : c.kernel.processes = k.processes) (selected : c.kernel.current = some tid)
      (run : (Exit.cleanup tid task (Exit.mmShared c.kernel tid task)).run c = .ok ((),c4)) :
      InitEmpty c4.kernel ∧ c4.kernel.current = some tid ∧
        c4.kernel.task? tid = some {task with threadOrder := 0} := by
    have lookup (id : Tid) : c.kernel.task? id =
        if tid = id then some {task with threadOrder := 0} else k.task? id := by
      simp only [KernelData.task?,tasks,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
        Std.TreeMap.getElem?_erase,tid_compare_eq]
      split <;> rfl
    have gw : GateWaits c.kernel := by
      intro id t e w hit ph
      rw [lookup] at hit
      split at hit
      · cases hit; change task.phase = _ at ph; rw [phase] at ph; cases ph
      · exact waits _ _ _ _ hit ph
    have pc : InitEmpty c.kernel :=
      Keeps.of_processes (k := k) groups (Keeps.modifyProcess _ _ _ (fun _ => rfl) m)
    have atTid : c.kernel.task? tid = some {task with threadOrder := 0} := by
      rw [lookup, ite_eq_left rfl]
    have eqs {v : KernelData} (frame : Procs.MemoryFrame c.kernel v) :
        InitEmpty v ∧ v.current = some tid ∧ v.task? tid = some {task with threadOrder := 0} := by
      cases frame
      exact ⟨Keeps.of_processes rfl pc, selected, atTid⟩
    exact eqs (Procs.MemoryFrame.exitCleanup gw run)
  obtain ⟨m4,current4,row4⟩ := start rfl rfl rfl cleaned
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
  have m5 : InitEmpty c5.kernel := by
    rw [kernel5]
    exact Keeps.setTask _ _ _ m4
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
    rw [kernel5, task?_setTask, ite_eq_left rfl]
  have ready5 := at5.ready ready
  cases work with
  | killed file _ => exact execFatal m5 ready5 current5 found5 ran
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed, c6, asked, ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact execFatal (same6 ▸ m5) (same6 ▸ ready5) (same6 ▸ current5) (same6 ▸ found5) ran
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
      have m6 : InitEmpty c6.kernel := same6 ▸ m5
      have notInit : task.process ≠ .namespaceInit := fun eq =>
        child (leader.symm.trans (congrArg ProcessId.leaderTid eq))
      have post {b : KernelData} {es} {group : Process}
          (groups : b.processes = c6.kernel.processes.insert task.process group)
          (socks : OnlyVsockSockets b)
          (run : b.releaseDepartedE [task] = .ok (uc10,es)) : InitEmpty uc10 := by
        have pb : InitEmpty b :=
          Keeps.of_processes (k := {c6.kernel with processes := c6.kernel.processes.insert task.process group})
            groups (Keeps.insert c6.kernel group notInit m6)
        obtain ⟨_,gs⟩ := MaskSteps.releaseDeparted socks run
        exact Keeps.of_processes gs pb
      apply post (run := released)
      · rfl
      · exact fun id sock hit => socks6 id sock hit

set_option maxHeartbeats 3200000 in
private theorem execute {k0 : KernelData} {tid : Tid} {task : Task} {raw : RawArguments} {entry}
    (m : InitEmpty k0) (waits : GateWaits k0) (ready : Files.DeliveryReady k0) (sockets : OnlyVsockSockets k0)
    (current : k0.current = some tid) (found : k0.task? tid = some task)
    (phase : task.phase = .syscall entry) (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid) :
    Outcomes (fun g => g = k0) (fun _ g => InitEmpty g) (Execve.execute raw) := by
  let cleared := k0.setTask tid (LinuxLemmas.Execve.limitCleared task)
  have waits1 : GateWaits (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
    waits.setTask tid _ (fun e w ph => waits _ _ e w found ph)
  have waits1L : GateWaits (cleared) :=
    waits.setTask tid _ (fun e w ph => waits _ _ e w found ph)
  have ready1 : Files.DeliveryReady (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) := by
    refine ⟨ready.root, ?_,ready.actions⟩
    rw [task?_setTask,ite_eq_right child]
    exact ready.init
  have ready1L : Files.DeliveryReady (cleared) := by
    refine ⟨ready.root, ?_,ready.actions⟩
    rw [task?_setTask,ite_eq_right child]
    exact ready.init
  have ret0 : ∀ g, g = k0 → InitEmpty g := fun _ eq => eq ▸ m
  have ret1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → InitEmpty g :=
    fun _ eq => eq ▸ Keeps.setTask _ _ _ m
  have retL (_ : task.credentials.processLimitFlag = .possible) : ∀ g, g = cleared → InitEmpty g :=
    fun _ eq => eq ▸ Keeps.setTask _ _ _ m
  have currentTask0 : ∀ g, g = k0 → g.currentTask? = some task := by
    rintro g rfl
    simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → g.current = some tid := by
    rintro g rfl
    exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (fun _ g => InitEmpty g) (Execve.complete work) := by
    intro ctx last out eq1 ran
    have found1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      rw [task?_setTask,ite_eq_left rfl]
    exact execComplete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (eq1 ▸ Keeps.setTask _ _ _ m) (eq1 ▸ waits1)
      (eq1 ▸ ready1) (by rw [eq1]; exact fun id sock hit => sockets id sock hit)
      (by rw [eq1]; exact current) (eq1 ▸ found1) phase child leader ran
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
  exact Outcomes.execute (T := fun _ g => InitEmpty g) (raw := raw) current found peersEmpty
    (fun _ => ret0) (fun p _ => retL p) (fun _ => ret1) leaf start ran

/-- A child's `execve` keeps init's empty signal table. -/
theorem execve {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (m : InitEmpty s.external)
    (call : KernelData.PendingSyscall s.external t) (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : InitEmpty r.kernel := by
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
  apply dispatch m (handler := fun raw => growingStacks (Execve.execute raw)) rfl _ ran
  intro last out body
  refine retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g) (Q := fun _ g => InitEmpty g)
    ?_ ?_ ⟨.refl _,mi.sockets⟩ body
  · intro g id start count perm kind held
    refine ⟨held.1.trans (Quiet.grow g id start count perm kind), ?_⟩
    unfold StackGrowth.grow
    split <;> exact held.2
  · intro ctx last v held run
    obtain ⟨quiet,sockets⟩ := held
    have lookup (x : Tid) : ctx.kernel.task? x = s.external.task? x := by simp only [KernelData.task?,quiet.tasks]
    apply execute (Keeps.of_setter_tables quiet m) (facts.waits.of_tasks quiet.tasks)
      ((Handled.of_quiet quiet).ready ready) sockets (quiet.current.trans current) ((lookup t).trans found)
      phase child leader _ rfl run
    intro other t' got same
    rcases alone other t' ((lookup other).symm.trans got) with mine | isInit
    · exact mine
    · subst isInit
      obtain rfl := Option.some.inj (initFound.symm.trans ((lookup _).symm.trans got))
      exact (apart same).elim

/-! ## The source-local boot and step cases for init’s signal table -/

/-- **G5.** Init's signal table is empty. -/
def InitSignalsEmpty (s : KernelState) : Prop := InitEmpty s.external

theorem Keeps.departs {k u : KernelData} (d : Departs k u) : Keeps k u :=
  Keeps.of_groups fun id g got => by
    obtain ⟨g0, was, same, _⟩ := d.groups id g got
    exact ⟨g0, was, same⟩

/-- A reply step: a completed call, an exit stage or a clone start. -/
theorem reply {h s w u answers es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : InitEmpty s.external) (step : Engine.step P s (.reply answers) = .next u es) :
    InitEmpty u.external := by
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran done_ allowed kept ready noRestore init common fork openRows
      ordinaryStorage devices metadata writerSettings stored timers exec exitGroup after =>
    apply Keeps.of_rows after.rows
    by_cases root : tid = pid1
    · subst tid
      refine parent inv mi old call ran fun nr => ?_
      intro p got
      rw [ForkRows.Frame.initGroup (fork nr)] at got
      exact old p got
    · exact child mi old call root ran (fun nr => execve inv mi old call nr ran)
        (fun nr => Keeps.departs (exitGroup nr) old)
  | start current found phase ran done_ stores noStore started tasks groups stored timers rows =>
    exact Keeps.of_rows rows old
  | exit r current found phase ran done_ stage release notify stored timers outcome after =>
    exact Keeps.of_rows after.rows (Keeps.departs stage old)

/-- **The step.** Every engine step keeps init's empty signal table. -/
theorem step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : InitSignalsEmpty s) (step : Engine.step P s d = .next u es) : InitSignalsEmpty u := by
  cases d with
  | run i => exact Keeps.runEdits (KernelFrame.run_edits mi step) old
  | schedule tid => exact Keeps.of_rows (KernelFrame.schedule mi step).rows old
  | resume tid a => exact Sub.KfFields.RetryWalk.preserve (F := InitEmpty) mi old step
  | network id ev => exact Keeps.network step old
  | reply a => exact reply inv mi old step
  | trigger _ _ => exact (show False from KernelFrame.accepted mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal _ => exact (show False from KernelFrame.accepted mi step).elim

/-- Boot installs init with no signal action. -/
theorem boot {b s} (_ : BootOk installed gateElf b) (loaded : sBoot installed gateElf b = some s) :
    InitSignalsEmpty s :=
  Files.weights_boot_signal_actions loaded

end ProvableZdr.Gate.Proof.Sub.MTruncate.InitSig
