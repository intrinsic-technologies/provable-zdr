import ProvableZdr.Gate.Proof.Sub.KfSigkill.LoaderFatal
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalGoodDeliver
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentExec
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvExec

/-! # The child's `execve` (59): `ConditionalStep` and the loader death

Two walks of `Execve.execute` for the child alone in its group (`ChildCases.childApart`):

* the kernel walk: a copy of the parent's `ReplyCurrentExec.lean` with `ConditionalStep L tid base` in place
  of `ResumeKillStep tgt base`. A loader death (`Execve.fatal`) stages the group's exit with the
  loader's SIGSEGV status (`staged_good_when`), which `ConditionalStatus L` allows when `L` holds, and leaves the
  child exiting. `L` is asked for only when the call ends in `.exits`;
* the events walk: a copy of the parent's `EvExec.lean` for the loader's event. The call ends in
  `.exits` exactly when it appends `Event.execLoaderDeath` of the child. Up to `complete` the call
  only reads; the installed image's `setReleased` appends only release outputs
  (`KernelData.mem_releaseOutputs`).

So a loader death of the child, as its handler events show it, is the only way the call stages
SIGSEGV, and it leaves the child exiting without executing (`execve_g`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk Execs
open Contracts.Reply.HandlerEvents

/-! ## The loader death -/

/-- Copy of `Procs.ExitGroupCall.members` with the child alone in its group in place of
`TaskLeaders`. -/
theorem members_alone {k : KernelData} {tid : Tid} {task : Task} (found : k.task? tid = some task)
    (alone : ∀ id t, k.task? id = some t → t.process = task.process → id = tid) :
    k.threadsInOrder task.process = [(tid, task)] := by
  let bs := k.tasks.toList.filter fun (p : Tid × Task) => p.2.process == task.process
  have own : (tid, task) ∈ bs := List.mem_filter.mpr ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,
    beq_self_eq_true _⟩
  have only : ∀ p ∈ bs, p = (tid, task) := by
    rintro ⟨id, t⟩ hit
    obtain ⟨listed, grouped⟩ := List.mem_filter.mp hit
    have row : k.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    obtain rfl : id = tid := alone id t row (beq_iff_eq.mp grouped)
    exact congrArg (fun y => (id,y)) (Option.some.inj (row.symm.trans found))
  have distinct : bs.Pairwise (fun a b => compare a.1 b.1 ≠ .eq) :=
    k.tasks.distinct_keys_toList.filter _
  have single : bs = [(tid, task)] := by
    cases eq : bs with
    | nil => rw [eq] at own; cases own
    | cons p ps =>
      have one := only p (eq ▸ List.mem_cons_self ..)
      cases ps with
      | nil => rw [one]
      | cons x xs =>
        have two := only x (eq ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [eq, one, two] at distinct
        exact ((List.pairwise_cons.mp distinct).1 _ (List.mem_cons_self ..) (by simp)).elim
  unfold KernelData.threadsInOrder
  change bs.mergeSort _ = _
  simp [single]

/-- Copy of the parent's `staged_exiting` with `members_alone`. -/
theorem staged_exiting_alone {k : KernelData} {c : Tid} {task : Task} (found : k.task? c = some task)
    (alone : ∀ id t, k.task? id = some t → t.process = task.process → id = c) (proc : Process)
    (status : ExitStatus) :
    ChildInExitPhase (VM.startGroupExitMembers k task.process proc status (k.threadsInOrder task.process)) c := by
  have members := members_alone found alone
  have ke : KillExiting (VM.startGroupExitMembers k task.process proc status
      (k.threadsInOrder task.process)) c := by
    rw [members]
    unfold VM.startGroupExitMembers
    simp only [List.foldl_cons, List.foldl_nil]
    apply KillExiting.current
    apply begin_exiting
    · exact found
    · exact members
  intro t hit
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp (ke t hit)
  exact ⟨w, exiting_of_work hw⟩

/-! ## The kernel walk -/

namespace GExec
variable {L : ExitConditions} {tid : Tid} {base : KernelData}

/-- The kernel post of the walk: `ConditionalStep` once `L` is granted for a call that ends in `.exits`,
and the child exiting after such a call. -/
def Post (L : ExitConditions) (tid : Tid) (base : KernelData) (out : Outcome) (g : KernelData) : Prop :=
  (out = .exits → L.loader) → ConditionalStep L tid base g ∧ (out = .exits → ChildInExitPhase g tid)

abbrev ExecStateG (L : ExitConditions) (tid : Tid) (base k : KernelData) := ConditionalStep L tid base k ∧ GateWaits k

theorem modProc (k : KernelData) (pid : ProcessId) (f : Process → Process)
    (same : ∀ p, processSignalView (f p) = processSignalView p) : ConditionalStep L tid k (k.modifyProcess pid f) := by
  apply ConditionalStep.setter
  refine ⟨fun _ => rfl, fun q => ?_⟩
  rw [Procs.process?_modifyProcess]
  split
  · subst q; cases k.process? pid <;> simp [same]
  · rfl

private theorem before_cleanup {k u : KernelData} {q : Tid} {task : Task} {entry}
    (h : ExecStateG L tid base k) (found : k.task? q = some task) (phase : task.phase = .syscall entry)
    (tasks : u.tasks = (k.tasks.erase q).insert q {task with threadOrder := 0})
    (groups : u.processes = k.processes) :
    ExecStateG L tid base u ∧ u.task? q = some {task with threadOrder := 0} ∧
      (∀ id, id ≠ q → u.task? id = k.task? id) := by
  have lookup (id : Tid) : u.task? id = if q = id then some {task with threadOrder := 0} else k.task? id := by
    simp only [KernelData.task?,tasks,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
      Std.TreeMap.getElem?_erase,tid_compare_eq]
    split <;> rfl
  refine ⟨⟨?_, ?_⟩, by simp only [lookup,ite_true], fun id ne => by rw [lookup, if_neg (Ne.symm ne)]⟩
  · refine h.1.trans (ConditionalStep.of_views
      (fun p hit => ⟨p, by simpa only [KernelData.process?, groups] using hit, rfl, rfl,
        fun _ m => .inl m⟩) ?_)
    intro t hit
    rw [lookup] at hit
    split at hit
    · rename_i same; subst same; cases hit
      exact ⟨task, found, rfl, fun _ m => .inl m⟩
    · exact ⟨t, hit, rfl, fun _ m => .inl m⟩
  · intro id t e w hit ph
    rw [lookup] at hit
    split at hit
    · subst id; cases hit; change task.phase = _ at ph; rw [phase] at ph; cases ph
    · exact h.2 _ _ _ _ hit ph

private theorem built {k u : KernelData} {q : Tid} {task fresh : Task} {pid : ProcessId} {p group : Process}
    (h : ConditionalStep L tid base k) (row : k.task? q = some task) (hit : k.process? pid = some p)
    (tasks : u.tasks = k.tasks.insert q fresh) (groups : u.processes = k.processes.insert pid group)
    (work : fresh.exitWork = task.exitWork) (pend : fresh.pendingSignals = task.pendingSignals)
    (rel : p.groupExit = group.groupExit ∧ p.leaderExitStatus = group.leaderExitStatus)
    (shared : ∀ i ∈ group.sharedPending, i ∈ p.sharedPending ∨ i.number = Signal.SIGKILL) :
    ConditionalStep L tid base u := by
  have m := h.trans (ConditionalStep.set row fresh work pend)
  refine m.trans (ConditionalStep.of_views (fun g got => ?_) (fun t got => ?_))
  · letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
    simp only [KernelData.process?,groups,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
      Std.compare_eq_iff_eq] at got
    split at got
    · rename_i same; subst same; cases got; exact ⟨p, hit, rel.1, rel.2, shared⟩
    · refine ⟨g, ?_, rfl, rfl, fun _ m => .inl m⟩
      show k.process? _ = some g
      simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got
  · have eq : u.task? tid = (k.setTask q fresh).task? tid := by
      simp only [KernelData.task?, tasks]
      rfl
    exact ⟨t, eq ▸ got, rfl, fun _ m => .inl m⟩

/-- The loader death in the kernel walk. -/
private theorem fatalG {ctx last : Context} {file : FileId} {out : Outcome} {cur : Task}
    (m : ConditionalStep L tid base ctx.kernel) (ready : Files.DeliveryReady ctx.kernel) (child : tid ≠ pid1)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some cur)
    (own : cur.process = tid.toProcessId)
    (alone : ∀ id t, ctx.kernel.task? id = some t → t.process = tid.toProcessId → id = tid)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out, last)) : Post L tid base out last.kernel := by
  obtain ⟨p, hp, rfl, _, hk⟩ := loader_fatal_run ready child current found own ran
  intro granted
  have l := granted rfl
  rw [hk]
  have lead : LeaderT tid ctx.kernel := fun t hit => by
    rw [found] at hit; cases hit; exact own
  refine ⟨m.trans (staged_good_when child hp lead (fun _ _ => by exact .inr ⟨rfl, rfl, l⟩) (fun _ _ => by simp [found])),
    fun _ => ?_⟩
  have ex := staged_exiting_alone found (fun id t hit pr => alone id t hit (pr.trans own)) p
    (.killed Signal.SIGSEGV true)
  rw [own] at ex
  exact ex

private theorem group_read {c l : Context} {p : Process} (ran : getProcess.run c = .ok (p,l)) :
    c.kernel.currentProcess? = some p := by
  unfold getProcess at ran
  have ran := Transfers.run_get_bind ran
  split at ran
  · cases ran; assumption
  · contradiction

set_option maxHeartbeats 3200000 in
private theorem complete {ctx last : Context} {work : PendingExec} {out : Outcome} {task : Task} {entry}
    (h : ExecStateG L tid base ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (phase : task.phase = .syscall entry) (child : tid ≠ pid1) (own : task.process = tid.toProcessId)
    (alone : ∀ id t, ctx.kernel.task? id = some t → t.process = tid.toProcessId → id = tid)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) : Post L tid base out last.kernel := by
  have leader : task.process.leaderTid = tid := by rw [own]; rfl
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
  have mk : ExecStateG L tid base k := ⟨h.1.trans (modProc _ task.process
    (fun p => {p with exitedLeader := none, signalTarget := none}) (fun _ => rfl)), h.2.of_tasks rfl⟩
  have start {c : Context} (tasks : c.kernel.tasks = (k.tasks.erase tid).insert tid {task with threadOrder := 0})
      (groups : c.kernel.processes = k.processes) (selected : c.kernel.current = some tid)
      (run : (Exit.cleanup tid task (Exit.mmShared c.kernel tid task)).run c = .ok ((),c4)) :
      ConditionalStep L tid base c4.kernel ∧ c4.kernel.current = some tid ∧
        c4.kernel.task? tid = some {task with threadOrder := 0} ∧
        (∀ id, id ≠ tid → c4.kernel.task? id = k.task? id) := by
    obtain ⟨rows, atTid, others⟩ := before_cleanup mk (show k.task? tid = some task from found) phase
      tasks groups
    have frame := Procs.MemoryFrame.exitCleanup rows.2 run
    have eqs {v : KernelData} (frame : Procs.MemoryFrame c.kernel v) :
        v.current = some tid ∧ v.task? tid = some {task with threadOrder := 0} ∧
          (∀ id, id ≠ tid → v.task? id = k.task? id) := by
      cases frame; exact ⟨selected, atTid, others⟩
    exact ⟨Gk.memory rows.1 frame, eqs frame⟩
  obtain ⟨m4, current4, row4, others4⟩ := start rfl rfl rfl cleaned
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
  obtain rfl : tid = tid' := Option.some.inj (current4.symm.trans cur4)
  obtain rfl : task4 = {task with threadOrder := 0} := Option.some.inj (found4.symm.trans row4)
  have m5 : ConditionalStep L tid base c5.kernel := by
    rw [kernel5]
    exact m4.trans (ConditionalStep.set found4 _ rfl rfl)
  have at5 : Departs ctx.kernel c5.kernel := by
    rw [kernel5]
    exact at4.trans (Departs.setTask _ found4
      ⟨rfl, rfl, rfl, fun _ pending => pending, fun _ waits => waits, fun _ => rfl,
        fun w exiting => ⟨w, exiting⟩⟩ child)
  have socks5 : OnlyVsockSockets c5.kernel := by
    rw [kernel5]
    exact fun id sock got => socks4 id sock got
  have current5 : c5.kernel.current = some tid := by rw [kernel5]; exact cur4
  have found5 : c5.kernel.task? tid =
      some (Rseq.clear {{task with threadOrder := 0} with robustHead := 0, clearChildTid := 0}) := by
    rw [kernel5, task?_setTask, if_pos rfl]
  have alone5 : ∀ id t, c5.kernel.task? id = some t → t.process = tid.toProcessId → id = tid := by
    intro id t hit pr
    by_cases same : id = tid
    · exact same
    · rw [kernel5, task?_setTask, if_neg (Ne.symm same), others4 id same] at hit
      exact alone id t hit pr
  have ready5 := at5.ready ready
  cases work with
  | killed file _ => exact fatalG m5 ready5 child current5 found5 (by exact own) alone5 ran
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed, c6, asked, ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact fatalG (same6 ▸ m5) (same6 ▸ ready5) child (same6 ▸ current5) (same6 ▸ found5) (by exact own)
        (same6 ▸ alone5) ran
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
      have post {b u : KernelData} {es} {new : Task} {group : Process}
          (tasks : b.tasks = c6.kernel.tasks.insert tid new)
          (groups : b.processes = c6.kernel.processes.insert task.process group)
          (work : new.exitWork =
            (Rseq.clear {{task with threadOrder := 0} with robustHead := 0, clearChildTid := 0}).exitWork)
          (pend : new.pendingSignals =
            (Rseq.clear {{task with threadOrder := 0} with robustHead := 0, clearChildTid := 0}).pendingSignals)
          (rel : proc.groupExit = group.groupExit ∧ proc.leaderExitStatus = group.leaderExitStatus)
          (shared : ∀ i ∈ group.sharedPending, i ∈ proc.sharedPending ∨ i.number = Signal.SIGKILL)
          (socks : OnlyVsockSockets b)
          (run : b.releaseDepartedE [task] = .ok (u,es)) : ConditionalStep L tid base u := by
        have m := built (same6 ▸ m5) row6 process tasks groups work pend rel shared
        obtain ⟨ts,gs⟩ := MaskSteps.releaseDeparted socks run
        exact m.trans (.tables ts gs)
      have rows : ConditionalStep L tid base uc10 := by
        apply post (run := released)
        · rfl
        · rfl
        · simp only [Task.exitWork, Rseq.clear, phase]
        · rfl
        · exact ⟨rfl, rfl⟩
        · exact fun _ m => .inl m
        · exact fun id sock hit => socks6 id sock hit
      exact fun _ => ⟨rows, fun bad => by cases bad⟩

set_option maxHeartbeats 3200000 in
private theorem execute {k0 : KernelData} {task : Task} {raw : RawArguments} {entry}
    (m : ExecStateG L tid base k0) (ready : Files.DeliveryReady k0) (sockets : OnlyVsockSockets k0)
    (current : k0.current = some tid) (found : k0.task? tid = some task)
    (phase : task.phase = .syscall entry) (child : tid ≠ pid1) (own : task.process = tid.toProcessId)
    (alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid) :
    Outcomes (fun g => g = k0) (Post L tid base) (Execve.execute raw) := by
  let cleared := k0.setTask tid (LinuxLemmas.Execve.limitCleared task)
  have m1 : ExecStateG L tid base (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
    ⟨m.1.trans (ConditionalStep.set found _ rfl rfl),
      m.2.setTask tid _ (fun e w ph => m.2 _ _ e w found ph)⟩
  have m1L : ExecStateG L tid base (cleared) :=
    ⟨m.1.trans (ConditionalStep.set found _ rfl rfl),
      m.2.setTask tid _ (fun e w ph => m.2 _ _ e w found ph)⟩
  have ready1 : Files.DeliveryReady (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) := by
    refine ⟨ready.root, ?_,ready.actions⟩
    rw [task?_setTask,ite_eq_right child]
    exact ready.init
  have ready1L : Files.DeliveryReady (cleared) := by
    refine ⟨ready.root, ?_,ready.actions⟩
    rw [task?_setTask,ite_eq_right child]
    exact ready.init
  have ret0 : ∀ v g, g = k0 → Post L tid base (.returns v) g :=
    fun _ _ eq _ => ⟨eq ▸ m.1, fun bad => by cases bad⟩
  have ret1 : ∀ v g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → Post L tid base (.returns v) g :=
    fun _ _ eq _ => ⟨eq ▸ m1.1, fun bad => by cases bad⟩
  have retL (_ : task.credentials.processLimitFlag = .possible) : ∀ v g, g = cleared → Post L tid base (.returns v) g :=
    fun _ _ eq _ => ⟨eq ▸ m1L.1, fun bad => by cases bad⟩
  have currentTask0 : ∀ g, g = k0 → g.currentTask? = some task := by
    rintro g rfl
    simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → g.current = some tid := by
    rintro g rfl
    exact current
  have alone1 : ∀ id t, (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? id = some t →
      t.process = tid.toProcessId → id = tid := by
    intro id t hit pr
    rw [task?_setTask] at hit
    split at hit
    · rename_i same; exact same.symm
    · exact alone id t hit (pr.trans own.symm)
  have alone1L : ∀ id t, (cleared).task? id = some t →
      t.process = tid.toProcessId → id = tid := by
    intro id t hit pr
    rw [task?_setTask] at hit
    split at hit
    · rename_i same; exact same.symm
    · exact alone id t hit (pr.trans own.symm)
  have leaf (work : PendingExec) : Outcomes (fun g => g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (Post L tid base) (Execve.complete work) := by
    intro ctx last out eq1 ran
    have found1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      rw [task?_setTask,ite_eq_left rfl]
    exact complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (eq1 ▸ m1) (eq1 ▸ ready1)
      (by rw [eq1]; exact fun id sock hit => sockets id sock hit)
      (by rw [eq1]; exact current) (eq1 ▸ found1) phase child own (eq1 ▸ alone1) ran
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
  exact Outcomes.execute (T := Post L tid base) (raw := raw) current found peersEmpty
    ret0 retL ret1 leaf start ran

end GExec

open GExec in
/-- The kernel walk of the child's `execve`: `ConditionalStep` when `L` holds for a call ending in
`.exits`, and such a call leaves the child exiting. Site facts at the source, as in `execve_rk`. -/
theorem execve_post {h s w answers r} {L : ExitConditions} {tid : Tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (exitsL : r.outcome = .exits → L.loader) :
    ConditionalStep L tid s.external r.kernel ∧ (r.outcome = .exits → ChildInExitPhase r.kernel tid) := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : tid ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  obtain ⟨_, alone, init, initFound, holds, differs, apart⟩ := ChildCases.childApart mi found child
  obtain ⟨index, facts⟩ := mi.procs
  have own : call.task.process = tid.toProcessId := facts.leaders tid call.task found
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  rw [number] at ran
  obtain ⟨lastR, runR, _, _⟩ := Cleanup.OpenEvents.dispatch_outcome_frame
    (body := fun raw => growingStacks (Execve.execute raw)) rfl ran
  refine (dispatch_rel (R := fun g => ConditionalStep L tid s.external g ∧ (r.outcome = .exits → ChildInExitPhase g tid))
    (post := fun _ => True) (handler := fun raw => growingStacks (Execve.execute raw)) rfl ?_ ?_ ran).1
  · intro last out body
    have pair := Prod.mk.inj (Except.ok.inj (body.symm.trans runR))
    obtain ⟨rfl, rfl⟩ := pair
    refine ⟨?_, trivial⟩
    refine retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g) (Q := GExec.Post L tid s.external)
      ?_ ?_ ⟨.refl _,mi.sockets⟩ body exitsL
    · intro g id start count perm kind held
      refine ⟨held.1.trans (Quiet.grow g id start count perm kind), ?_⟩
      unfold StackGrowth.grow
      split <;> exact held.2
    · intro ctx last v held run
      obtain ⟨quiet,sockets⟩ := held
      have lookup (x : Tid) : ctx.kernel.task? x = s.external.task? x := by
        simp only [KernelData.task?,quiet.tasks]
      apply execute ⟨ConditionalStep.tables quiet.tasks quiet.processes, facts.waits.of_tasks quiet.tasks⟩
        ((Handled.of_quiet quiet).ready ready) sockets (quiet.current.trans current)
        ((lookup tid).trans found) phase child own _ rfl run
      intro other t' got same
      rcases alone other t' ((lookup other).symm.trans got) with mine | isInit
      · exact mine
      · subst isInit
        obtain rfl := Option.some.inj (initFound.symm.trans ((lookup _).symm.trans got))
        exact (apart same).elim
  · intro mid u held q
    refine ⟨held.1.trans (.tables q.tasks q.processes), fun ex t hit => held.2 ex t ?_⟩
    simpa only [KernelData.task?, q.tasks] using hit

/-! ## The events walk -/

/-- A loader death of `tid` among the events. -/
def LoaderIn (tid : Tid) (es : List Event) : Prop :=
  ∃ file, Event.execLoaderDeath tid.toProcessId file ∈ es

/-- From a kernel in `S` and events without a loader death of `tid`, a run of `op` ends in `.exits`
exactly when it appends one. -/
def XAt (tid : Tid) (S : KernelData → Prop) (op : SysM Outcome) : Prop :=
  ∀ {ctx v last}, S ctx.kernel → op.run ctx = .ok (v,last) → ¬ LoaderIn tid ctx.events →
    (v = .exits ↔ LoaderIn tid last.events)

namespace XAt
variable {tid : Tid} {S : KernelData → Prop}

theorem growing {op : SysM Outcome} (site : KernelData → Prop)
    (grow : ∀ k id start count perm kind, site k → site (StackGrowth.grow k id start count perm kind))
    (body : XAt tid site op) {ctx v last} (start : site ctx.kernel)
    (ran : (growingStacks op).run ctx = .ok (v,last)) (old : ¬ LoaderIn tid ctx.events) :
    v = .exits ↔ LoaderIn tid last.events := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize hf : ctx.answers.length + 1 = fuel at ran
  generalize hk : ctx.kernel = k at ran start
  generalize ha : ctx.answers = ans at ran
  clear hf hk ha
  induction fuel generalizing k ans with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran <;> first | exact ih _ (grow _ _ _ _ _ _ start) _ ran | contradiction
    · rename_i value mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact body (ctx := ⟨k,ans,ctx.events,some [],ctx.cpu⟩) (last := mid) start ok old
    · contradiction

end XAt

namespace GExec
open EvExec
variable {tid : Tid}

set_option maxHeartbeats 3200000 in
private theorem xComplete {ctx last : Context} {work : PendingExec} {out : Outcome} {task : Task} {entry}
    (ready : Files.DeliveryReady ctx.kernel) (waits : GateWaits ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (phase : task.phase = .syscall entry) (child : tid ≠ pid1) (own : task.process = tid.toProcessId)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) (old : ¬ LoaderIn tid ctx.events) :
    (out = .exits ↔ LoaderIn tid last.events) := by
  have leader : task.process.leaderTid = tid := by rw [own]; rfl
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
  have ev4 := EvCleanup.cleanup _ _ _ cleaned
  have start {c : Context}
      (tasks : c.kernel.tasks = ((ctx.kernel.modifyProcess task.process fun p =>
        {p with exitedLeader := none, signalTarget := none}).tasks.erase tid).insert tid {task with threadOrder := 0})
      (selected : c.kernel.current = some tid)
      (run : (Exit.cleanup tid task (Exit.mmShared c.kernel tid task)).run c = .ok ((),c4)) :
      c4.kernel.current = some tid ∧ c4.kernel.task? tid = some {task with threadOrder := 0} := by
    have lookup (id : Tid) : c.kernel.task? id = if tid = id then some {task with threadOrder := 0}
        else (ctx.kernel.modifyProcess task.process fun p =>
          {p with exitedLeader := none, signalTarget := none}).task? id := by
      simp only [KernelData.task?,tasks,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
        Std.TreeMap.getElem?_erase,tid_compare_eq]
      split <;> rfl
    have atTid : c.kernel.task? tid = some {task with threadOrder := 0} := by simp only [lookup, ite_true]
    have waitsK : GateWaits (ctx.kernel.modifyProcess task.process fun p =>
        {p with exitedLeader := none, signalTarget := none}) := waits.of_tasks rfl
    have waitsC : GateWaits c.kernel := by
      intro id t e w hit ph
      rw [lookup] at hit
      split at hit
      · subst id; cases hit; change task.phase = _ at ph; rw [phase] at ph; cases ph
      · exact waitsK _ _ _ _ hit ph
    have frame := Procs.MemoryFrame.exitCleanup waitsC run
    have eqs {v : KernelData} (frame : Procs.MemoryFrame c.kernel v) :
        v.current = some tid ∧ v.task? tid = some {task with threadOrder := 0} := by
      cases frame; exact ⟨selected, atTid⟩
    exact eqs frame
  obtain ⟨current4,row4⟩ := start rfl rfl cleaned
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
  obtain ⟨_, c5, modded, ran⟩ := run_bind_ok ran
  have ev5 := keepModTask _ modded
  obtain ⟨tid', task4, cur4, found4, kernel5⟩ := run_modifyCurrentTask modded
  obtain rfl : tid = tid' := Option.some.inj (current4.symm.trans cur4)
  obtain rfl : task4 = {task with threadOrder := 0} := Option.some.inj (found4.symm.trans row4)
  have at5 : Departs ctx.kernel c5.kernel := by
    rw [kernel5]
    exact at4.trans (Departs.setTask _ found4
      ⟨rfl, rfl, rfl, fun _ pending => pending, fun _ waits => waits, fun _ => rfl,
        fun w exiting => ⟨w, exiting⟩⟩ child)
  have ready5 := at5.ready ready
  have current5 : c5.kernel.current = some tid := by rw [kernel5]; exact cur4
  have found5 : c5.kernel.task? tid =
      some (Rseq.clear {{task with threadOrder := 0} with robustHead := 0, clearChildTid := 0}) := by
    rw [kernel5, task?_setTask, if_pos rfl]
  have old5 : ¬ LoaderIn tid c5.events := by rw [ev5, ev4]; exact old
  have fatalX {c l : Context} {file : FileId} {o : Outcome} (rd : Files.DeliveryReady c.kernel)
      (cu : c.kernel.current = some tid)
      (fd : c.kernel.task? tid =
        some (Rseq.clear {{task with threadOrder := 0} with robustHead := 0, clearChildTid := 0}))
      (r : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run c =
        .ok (o, l)) : (o = .exits ↔ LoaderIn tid l.events) := by
    obtain ⟨_, _, hv, hev, _⟩ := loader_fatal_run rd child cu fd (by exact own) r
    subst hv
    exact ⟨fun _ => ⟨file, by rw [hev]; simp⟩, fun _ => rfl⟩
  cases work with
  | killed file _ => exact fatalX ready5 current5 found5 ran
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed, c6, asked, ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    have old6 : ¬ LoaderIn tid c6.events := by rw [keepAllocationFailed _ asked]; exact old5
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact fatalX (same6 ▸ ready5) (same6 ▸ current5) (same6 ▸ found5) ran
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ran
      have ran := Transfers.run_get_bind ran
      obtain ⟨files, c7, gotTable, ran⟩ := run_bind_ok ran
      obtain ⟨eq7, _⟩ := Transfers.run_getFileTable gotTable
      rw [eq7] at ran
      obtain ⟨proc, c8, gotProc, ran⟩ := run_bind_ok ran
      have ev8 := keepGetProcess gotProc
      obtain ⟨cur9, c9, gotCur, ran⟩ := run_bind_ok ran
      obtain ⟨eq9, _⟩ := run_getCurrentTask gotCur
      rw [eq9] at ran
      obtain ⟨u, c10, lifted, ran10⟩ := run_bind_ok ran
      have same10 : c10 = _ := (run_liftM_gap_ok lifted).2
      obtain ⟨_, c11, setRun, tail⟩ := run_bind_ok ran10
      rw [setReleased_run] at setRun
      cases setRun
      cases tail
      refine ⟨fun bad => (by cases bad), fun loader => ?_⟩
      obtain ⟨f, mem⟩ := loader
      rcases List.mem_append.mp mem with l | r
      · rw [same10, ev8] at l
        exact (old6 ⟨f, l⟩).elim
      · obtain ⟨_, eq, _⟩ := KernelData.mem_releaseOutputs r
        cases eq

set_option maxHeartbeats 3200000 in
private theorem xExecute {k0 : KernelData} {task : Task} {raw : RawArguments} {entry}
    (ready : Files.DeliveryReady k0) (waits : GateWaits k0)
    (current : k0.current = some tid) (found : k0.task? tid = some task)
    (phase : task.phase = .syscall entry) (child : tid ≠ pid1) (own : task.process = tid.toProcessId)
    (alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid) :
    XAt tid (fun g => g = k0) (Execve.execute raw) := by
  have ready1 : Files.DeliveryReady (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) := by
    refine ⟨ready.root, ?_,ready.actions⟩
    rw [task?_setTask,ite_eq_right child]
    exact ready.init
  have waits1 : GateWaits (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
    waits.setTask tid _ (fun e w ph => waits _ _ e w found ph)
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
  intro ctx v last held ran old
  rcases LinuxLemmas.Execve.Trace.execute_cases current found peersEmpty held ran with
    ⟨value, rfl, events, _⟩ | ⟨work, mid, kernelMid, eventsMid, ran⟩
  · rw [events]
    exact ⟨fun bad => (by cases bad), fun hit => (old hit).elim⟩
  · have found1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? tid =
        some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      rw [task?_setTask,ite_eq_left rfl]
    exact xComplete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
      (kernelMid ▸ ready1) (kernelMid ▸ waits1) (by rw [kernelMid]; exact current) (kernelMid ▸ found1)
      phase child own ran (eventsMid ▸ old)

end GExec

open GExec in
/-- The events walk of the child's `execve`: it ends in `.exits` exactly when it appends a loader
death of the child. -/
theorem execve_loader {h s w answers r} {tid : Tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.outcome = .exits ↔ LoaderIn tid r.events := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : tid ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  obtain ⟨_, alone, init, initFound, holds, differs, apart⟩ := ChildCases.childApart mi found child
  obtain ⟨index, facts⟩ := mi.procs
  have own : call.task.process = tid.toProcessId := facts.leaders tid call.task found
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  rw [number] at ran
  obtain ⟨last, body, events⟩ := Cleanup.OpenEvents.dispatch_outcome_events
    (body := fun raw => growingStacks (Execve.execute raw)) rfl ran
  rw [events]
  refine XAt.growing (fun g => Quiet s.external g)
    (fun g id start count perm kind held => held.trans (Quiet.grow g id start count perm kind))
    ?_ (.refl _) body (fun l => by obtain ⟨_, m⟩ := l; cases m)
  intro ctx v last quiet run old
  have lookup (x : Tid) : ctx.kernel.task? x = s.external.task? x := by
    simp only [KernelData.task?,quiet.tasks]
  refine xExecute ((Handled.of_quiet quiet).ready ready) (facts.waits.of_tasks quiet.tasks)
    (quiet.current.trans current) ((lookup tid).trans found) phase child own ?_ rfl run old
  intro other t' got same
  rcases alone other t' ((lookup other).symm.trans got) with mine | isInit
  · exact mine
  · subst isInit
    obtain rfl := Option.some.inj (initFound.symm.trans ((lookup _).symm.trans got))
    exact (apart same).elim

/-- The child's `execve`: `ConditionalStep` once a loader death of the child grants `L`; a loader death
leaves the child exiting and does not execute. -/
theorem execve_g {h s w answers r} {L : ExitConditions} {tid : Tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (loader : LoaderIn tid r.events → L.loader) :
    ConditionalStep L tid s.external r.kernel ∧
      (LoaderIn tid r.events → ChildInExitPhase r.kernel tid ∧ ∀ e sp, r.outcome ≠ .executes e sp) := by
  have iff := execve_loader inv mi call number ran
  have kp := execve_post inv mi call number ran (fun ex => loader (iff.mp ex))
  refine ⟨kp.1, fun l => ⟨kp.2 (iff.mpr l), fun e sp bad => ?_⟩⟩
  have := (iff.mpr l).symm.trans bad
  cases this

end ProvableZdr.Gate.Proof.KfSigkill
