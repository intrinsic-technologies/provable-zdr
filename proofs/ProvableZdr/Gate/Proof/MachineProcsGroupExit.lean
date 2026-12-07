import ProvableZdr.Gate.Proof.MachineProcsRefine
import ProvableZdr.Gate.Proof.MachineProcsRows
import LinuxUserProofs.VM.ExitGroup

/-! The process field across the staging of a group exit (`startGroupExitMembers`): the state
after a fatal trap, `exit_group`, or a kill of a thread group none of whose tasks is in `exec`. -/

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.VM

private theorem groupEq' {a b : ProcessId} (eq : compare a b = .eq) : a = b := by
  cases a with | mk a =>
    cases b with | mk b =>
      simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
      exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)

local instance : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨groupEq'⟩

/-- The tables the group-exit staging never writes. -/
def restView (k : KernelData) :=
  (k.spaces, k.fileTables, k.fsContexts, k.fileSystem, k.openFiles, k.drivers.kvm, k.namespaceReaper,
    k.nextPidIdentity, k.notifyingChild)

structure ProcStaged (a b : Process) : Prop extends ProcRefines a b where
  identity : a.pidIdentity = b.pidIdentity
  leader : a.leaderExitStatus = b.leaderExitStatus

theorem ProcStaged.trans {a b c : Process} (ab : ProcStaged a b) (bc : ProcStaged b c) : ProcStaged a c :=
  ⟨⟨ab.exitedLeader.trans bc.exitedLeader,ab.parentThread.trans bc.parentThread,
    fun h => ab.exit (bc.exit h),fun h => ab.groupExit (bc.groupExit h)⟩,
    ab.identity.trans bc.identity,ab.leader.trans bc.leader⟩

/-- `v` is reached from `k` by task-row and group-exit-mark updates only. -/
structure Staged (k v : KernelData) : Prop where
  rows : ∀ key a, v.task? key = some a → ∃ b, k.task? key = some b ∧ RowRefines a b
  taskProc : ∀ key, (v.task? key).map (·.process) = (k.task? key).map (·.process)
  execKept : ∀ key b, k.task? key = some b → b.phase = .exec →
    ∃ a, v.task? key = some a ∧ a.phase = .exec
  records : ∀ q a, v.process? q = some a → ∃ b, k.process? q = some b ∧ ProcStaged a b
  present : ∀ q b, k.process? q = some b → ∃ a, v.process? q = some a
  rest : restView v = restView k

private theorem Staged.of_valid_rows {k : KernelData}
    (valid : ∀ tid task, k.task? tid = some task →
      task.rseq.all RseqRegistration.valid = true ∧ (!task.rseqNotify || task.rseq.isSome) = true) : Staged k k :=
  ⟨fun key a found => ⟨a,found,⟨rfl,rfl,rfl,rfl,id,(valid key a found).1,(valid key a found).2,
      id,fun e _ h => ⟨e,h⟩⟩⟩,
    fun _ => rfl,fun _ b found phase => ⟨b,found,phase⟩,
    fun _ a found => ⟨a,found,⟨⟨rfl,rfl,id,id⟩,rfl,rfl⟩⟩,fun _ b found => ⟨b,found⟩,rfl⟩

theorem Staged.refl {k : KernelData} (valid : k.tasksValid = true) : Staged k k :=
  Staged.of_valid_rows (fun _ _ found => row_rseq valid found)

theorem Staged.withExecs {k v : KernelData} (h : Staged k v) (e : Std.TreeMap Tid PendingExec compare) :
    Staged k {v with pendingExecs := e} :=
  ⟨h.rows,h.taskProc,h.execKept,h.records,h.present,h.rest⟩

theorem Staged.idle {k v : KernelData} (h : Staged k v) : Staged k {v with current := none} :=
  ⟨h.rows,h.taskProc,h.execKept,h.records,h.present,h.rest⟩

theorem Staged.modifyTask {k v : KernelData} (h : Staged k v) (id : Tid) (f : Task → Task)
    (step : ∀ t b, v.task? id = some t → k.task? id = some b → RowRefines t b → RowRefines (f t) b)
    (exec : ∀ t b, v.task? id = some t → k.task? id = some b → b.phase = .exec → t.phase = .exec →
      (f t).phase = .exec) :
    Staged k (v.modifyTask id f) := by
  refine ⟨?_,?_,?_,h.records,h.present,h.rest⟩
  · intro key a found
    rw [task?_modifyTask] at found
    split at found
    · subst key
      cases hv : v.task? id with
      | none => rw [hv] at found; exact absurd found (by simp)
      | some t =>
        rw [hv] at found
        obtain ⟨b,kb,r⟩ := h.rows id t hv
        cases Option.some.inj found
        exact ⟨b,kb,step t b hv kb r⟩
    · exact h.rows key a found
  · intro key
    rw [task?_modifyTask]
    split
    · subst key
      have e := h.taskProc id
      cases hv : v.task? id with
      | none => rw [hv] at e; exact e
      | some t =>
        obtain ⟨b,kb,r⟩ := h.rows id t hv
        rw [kb]
        exact congrArg some (step t b hv kb r).process
    · exact h.taskProc key
  · intro key b kb phase
    obtain ⟨a,va,pa⟩ := h.execKept key b kb phase
    rw [task?_modifyTask]
    split
    · subst key
      exact ⟨f a,by rw [va]; rfl,exec a b va kb phase pa⟩
    · exact ⟨a,va,pa⟩

theorem process?_modifyProcess (v : KernelData) (pid q : ProcessId) (g : Process → Process) :
    (v.modifyProcess pid g).process? q = if pid = q then (v.process? pid).map g else v.process? q := by
  simp only [KernelData.process?,KernelData.modifyProcess,Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify]
  by_cases same : pid = q
  · subst same
    simp
  · have ne : compare pid q ≠ .eq := fun e => same (groupEq' e)
    simp [ne,same]

theorem Staged.modifyProcess {k v : KernelData} (h : Staged k v) (pid : ProcessId) (g : Process → Process)
    (step : ∀ p, ProcStaged (g p) p) : Staged k (v.modifyProcess pid g) := by
  refine ⟨h.rows,h.taskProc,h.execKept,?_,?_,h.rest⟩
  · intro q a found
    rw [process?_modifyProcess] at found
    split at found
    · subst q
      cases hv : v.process? pid with
      | none => rw [hv] at found; exact absurd found (by simp)
      | some p =>
        rw [hv] at found
        obtain ⟨b,kb,r⟩ := h.records pid p hv
        cases Option.some.inj found
        exact ⟨b,kb,(step p).trans r⟩
    · exact h.records q a found
  · intro q b kb
    obtain ⟨a,va⟩ := h.present q b kb
    rw [process?_modifyProcess]
    split
    · subst q
      exact ⟨g a,by rw [va]; rfl⟩
    · exact ⟨a,va⟩

private theorem loop_invariant {α β : Type} (Q : β → Prop) (step : α → β → Id (ForInStep β))
    (kept : ∀ a b, Q b → match step a b with | .done b' | .yield b' => Q b')
    (xs : List α) (b : β) (start : Q b) : Q (forIn xs b step : Id β) := by
  induction xs generalizing b with
  | nil => exact start
  | cons a xs ih =>
    have h := kept a b start
    simp only [List.forIn_cons]
    cases e : step a b with
    | done v => rw [e] at h; exact h
    | yield v => rw [e] at h; exact ih v h

/-- Signal retargeting only marks other tasks for a shared-signal wake. -/
theorem retarget_invariant (Q : KernelData → Prop)
    (wake : ∀ (v : KernelData) (id : Tid), Q v →
      Q (v.modifyTask id fun t => {t with sharedSignalWake := true}))
    (k : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64) (start : Q k) :
    Q (k.retargetSignals tid task mask) := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · exact start
  · apply loop_invariant (fun (b : BitVec 64 × KernelData) => Q b.2)
    · intro a b hb
      by_cases stop : (b.1 == 0) = true
      · simp only [ite_eq_left stop]; exact hb
      · simp only [ite_eq_right stop]
        by_cases wakeUp : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
        · simp only [ite_eq_left wakeUp]; exact wake b.2 a.1 hb
        · simp only [ite_eq_right wakeUp]; exact hb
    · exact start

theorem Staged.retarget {k v : KernelData} (h : Staged k v) (tid : Tid) (task : Task) (mask : BitVec 64) :
    Staged k (v.retargetSignals tid task mask) := by
  apply retarget_invariant (fun v => Staged k v) _ v tid task mask h
  intro w id hw
  apply hw.modifyTask
  · intro t b _ _ r
    exact ⟨r.process,r.space,r.fileTable,r.fsContext,r.resources,r.rseq,r.notify,r.exec,r.blocked⟩
  · intro t b _ _ _ phase
    exact phase

theorem exit_isSome (p : Process) : p.exitStatus.isSome = p.leaderExitStatus.isSome := by
  unfold Process.exitStatus
  cases p.leaderExitStatus <;> rfl

/-- One member enters its exit: its row becomes `exiting` at the cleanup stage. -/
theorem Staged.beginThread {k v : KernelData} (h : Staged k v) (id : Tid) (member : Task)
    (status : ExitStatus) (snapshot : k.task? id = some member) (calm : member.phase ≠ .exec) :
    Staged k (Syscalls.Exit.beginThread v id member status false) := by
  unfold Syscalls.Exit.beginThread
  simp only [Id.run]
  split
  · exact h
  · rename_i working
    try dsimp only
    have idle : member.exitWork = none := by
      cases e : member.exitWork with
      | none => rfl
      | some w => exact absurd (by rw [e]; rfl) working
    have holds : member.holdsResources = true := by
      unfold Task.holdsResources
      rw [idle]
      rfl
    have marked (work : Task.ExitWork) :
        Staged k ((v.retargetSignals id member (~~~member.blockedSignals)).modifyTask id
          (fun t => Rseq.clear {t with phase := .exiting work, pendingSignals := []})) := by
      apply (h.retarget id member _).modifyTask
      · intro t b _ kb r
        cases Option.some.inj (snapshot.symm.trans kb)
        exact ⟨r.process,r.space,r.fileTable,r.fsContext,fun _ => holds,rfl,rfl,
          (fun x => by cases x),(fun _ _ x => by cases x)⟩
      · intro t b _ kb phase _
        cases Option.some.inj (snapshot.symm.trans kb)
        exact absurd phase calm
    have commit (p : Process) : ProcStaged {p with groupExit := p.groupExit <|> some status} p :=
      ⟨⟨rfl,rfl,fun x => by rw [exit_isSome] at x ⊢; exact x,
        fun x => by cases g : p.groupExit <;> simp_all⟩,rfl,rfl⟩
    repeat' split
    all_goals first
      | exact marked _
      | exact (marked _).modifyProcess _ _ commit

theorem Staged.fold {k : KernelData} (status : ExitStatus) (xs : List (Tid × Task)) :
    ∀ v, Staged k v → (∀ x ∈ xs, k.task? x.1 = some x.2 ∧ x.2.phase ≠ .exec) →
      Staged k (xs.foldl (fun w (id, member) => Syscalls.Exit.beginThread w id member status false) v) := by
  induction xs with
  | nil => exact fun _ h _ => h
  | cons x tail ih =>
    intro v h members
    obtain ⟨snapshot,calm⟩ := members x List.mem_cons_self
    exact ih _ (h.beginThread x.1 x.2 status snapshot calm)
      (fun y mem => members y (List.mem_cons_of_mem _ mem))

/-- The whole staging of a group exit. -/
private theorem Staged.start_group {k : KernelData} (initial : Staged k k) (pid : ProcessId)
    (proc : Process) (status : ExitStatus) (members : List (Tid × Task))
    (snapshot : ∀ x ∈ members, k.task? x.1 = some x.2 ∧ x.2.phase ≠ .exec) :
    Staged k (startGroupExitMembers k pid proc status members) := by
  unfold startGroupExitMembers
  dsimp only
  apply Staged.idle
  apply Staged.fold _ members _ _ snapshot
  apply Staged.modifyProcess
  · exact initial.withExecs _
  · intro p
    exact ⟨⟨rfl,rfl,fun x => by rw [exit_isSome] at x ⊢; exact x,fun _ => rfl⟩,rfl,rfl⟩

theorem Staged.groupExit {k : KernelData} (valid : k.tasksValid = true) (pid : ProcessId)
    (proc : Process) (status : ExitStatus) (members : List (Tid × Task))
    (snapshot : ∀ x ∈ members, k.task? x.1 = some x.2 ∧ x.2.phase ≠ .exec) :
    Staged k (startGroupExitMembers k pid proc status members) :=
  Staged.start_group (Staged.refl valid) pid proc status members snapshot

theorem beginThread_execs (v : KernelData) (id : Tid) (member : Task) (status : ExitStatus) :
    (Syscalls.Exit.beginThread v id member status false).pendingExecs = v.pendingExecs := by
  have kept (mask : BitVec 64) : (v.retargetSignals id member mask).pendingExecs = v.pendingExecs :=
    retarget_invariant (fun w => w.pendingExecs = v.pendingExecs) (fun _ _ h => h) v id member mask rfl
  unfold Syscalls.Exit.beginThread
  simp only [Id.run]
  split
  · rfl
  · try dsimp only
    repeat' split
    all_goals exact kept _

theorem groupExit_execs (k : KernelData) (pid : ProcessId) (proc : Process) (status : ExitStatus)
    (members : List (Tid × Task)) :
    (startGroupExitMembers k pid proc status members).pendingExecs =
      k.pendingExecs.filter fun t _ => !(k.task? t).any (fun (member : Task) => member.process == pid) := by
  have fold (st : ExitStatus) (xs : List (Tid × Task)) : ∀ v : KernelData,
      (xs.foldl (fun w (id, member) => Syscalls.Exit.beginThread w id member st false) v).pendingExecs =
        v.pendingExecs := by
    induction xs with
    | nil => exact fun _ => rfl
    | cons x tail ih => exact fun v => (ih _).trans (beginThread_execs v x.1 x.2 st)
  unfold startGroupExitMembers
  dsimp only
  exact fold _ members _

theorem blockedWait_congr {k u : KernelData} (files : u.openFiles = k.openFiles) (w : Wait) :
    u.taskWaitValid w = k.taskWaitValid w := by
  unfold KernelData.taskWaitValid
  rw [files]

theorem exit_isNone (p : Process) : p.exitStatus.isNone = p.leaderExitStatus.isNone := by
  unfold Process.exitStatus
  cases p.leaderExitStatus <;> rfl

/-- An idle successor whose task and process updates are staged preserves process validity
when its pending execs come from the source and still cover every surviving exec task. -/
theorem Staged.facts {k u : KernelData} {child} (st : Staged k u)
    (old : Facts {k with current := none} child) (idle : u.current = none)
    (surviving : ∀ x, x ∈ u.pendingExecs.toList → x ∈ k.pendingExecs.toList)
    (keepsExec : ∀ tid, k.pendingExecs.contains tid = true →
      (u.task? tid).any (·.phase == .exec) = true → u.pendingExecs.contains tid = true) : Facts u child := by
  have rest := st.rest
  unfold restView at rest
  simp only [Prod.mk.injEq] at rest
  obtain ⟨sp,ft,fs,fsys,files,_,reaper,next,quiet⟩ := rest
  have tasks : u.tasksValid = true := by
    apply tasksValid_refine old.tasks idle st.rows
    · intro q h
      change (k.process? q).any (·.exitStatus.isNone) = true at h
      cases kb : k.process? q with
      | none => rw [kb] at h; exact absurd h (by simp)
      | some b =>
        obtain ⟨a,ua⟩ := st.present q b kb
        obtain ⟨b',kb',r⟩ := st.records q a ua
        cases Option.some.inj (kb.symm.trans kb')
        rw [kb] at h
        rw [ua]
        simp only [Option.any_some] at h ⊢
        rw [exit_isNone,r.leader,← exit_isNone]
        exact h
    · intro id h; rw [sp]; exact h
    · intro id h; rw [ft]; exact h
    · intro id h; rw [fs]; exact h
    · exact surviving
    · exact keepsExec
    · intro x _ h
      change (k.task? x.1).any (·.phase == .exec) = true at h
      cases kb : k.task? x.1 with
      | none => rw [kb] at h; exact absurd h (by simp)
      | some b =>
        rw [kb] at h
        have pb : b.phase = .exec := by simpa using h
        obtain ⟨a,ua,pa⟩ := st.execKept x.1 b kb pb
        rw [ua]
        simp [pa]
    · intro f h; rw [fsys]; exact h
    · intro w h; rw [blockedWait_congr files]; exact h
  have groups : u.processesValid = true := by
    apply processesValid_refine old.groups (quiet.trans old.noNotification) st.taskProc reaper _ next
    · intro q a ua
      obtain ⟨b,kb,r⟩ := st.records q a ua
      exact ⟨b,kb,r.toProcRefines⟩
    · intro q
      change (u.process? q).map (·.pidIdentity) = (k.process? q).map (·.pidIdentity)
      cases ua : u.process? q with
      | none =>
        cases kb : k.process? q with
        | none => rfl
        | some b =>
          obtain ⟨a,ua'⟩ := st.present q b kb
          exact absurd (ua.symm.trans ua') (by simp)
      | some a =>
        obtain ⟨b,kb,r⟩ := st.records q a ua
        rw [kb]
        exact congrArg some r.identity
  refine ⟨old.domain.of_domains ?_ ?_,tasks,groups,?_,?_,?_,quiet.trans old.noNotification,?_,?_⟩
  · intro tid mem
    obtain ⟨a,ua⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp mem)
    obtain ⟨b,kb,_⟩ := st.rows tid a ua
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some kb)
  · intro q mem
    obtain ⟨a,ua⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp mem)
    obtain ⟨b,kb,_⟩ := st.records q a ua
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some kb)
  · intro call _ _
    have selected : u.current = some pid1 := call.selected
    rw [idle] at selected
    cases selected
  · intro q a ua other
    obtain ⟨b,kb,r⟩ := st.records q a ua
    rw [r.parentThread]
    exact old.parents q b kb other
  · intro id a ua
    obtain ⟨b,kb,r⟩ := st.rows id a ua
    rw [r.process]
    exact old.leaders id b kb
  · apply old.initParent.of_records
    intro p got
    obtain ⟨prior, was, row⟩ := st.records .namespaceInit p got
    exact ⟨prior, was, row.parentThread⟩

  · intro tid t entry wait found blocked
    obtain ⟨prior, was, relation⟩ := st.rows tid t found
    obtain ⟨saved, phase⟩ := relation.blocked entry wait blocked
    exact old.waits tid prior saved wait was phase

/-- The process field after the staging of a group exit of `pid`, none of whose tasks is in
`exec`. The successor is idle. -/
theorem Facts.groupExitFromIdle {k : KernelData} {child : Option Tid}
    (old : Facts {k with current := none} child) (pid : ProcessId)
    (proc : Process) (status : ExitStatus) (members : List (Tid × Task))
    (snapshot : ∀ x ∈ members, k.task? x.1 = some x.2 ∧ x.2.phase ≠ .exec)
    (calm : ∀ tid t, k.task? tid = some t → t.process = pid → t.phase ≠ .exec) :
    Facts (startGroupExitMembers k pid proc status members) child := by
  have st := Staged.start_group (k := k) (Staged.of_valid_rows (fun _ _ found => row_rseq old.tasks found))
    pid proc status members snapshot
  have idle : (startGroupExitMembers k pid proc status members).current = none := rfl
  have execsEq := groupExit_execs k pid proc status members
  generalize startGroupExitMembers k pid proc status members = u at st idle execsEq ⊢
  apply st.facts old idle
  · intro x mem
    rw [execsEq,Std.TreeMap.toList_filter] at mem
    exact (List.mem_filter.mp mem).1
  · intro tid had exec
    cases ua : u.task? tid with
    | none => rw [ua] at exec; exact absurd exec (by simp)
    | some a =>
      rw [ua] at exec
      have pa : a.phase = .exec := by simpa using exec
      obtain ⟨b,kb,r⟩ := st.rows tid a ua
      have other : b.process ≠ pid := fun e => calm tid b kb e (r.exec pa)
      obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp
        (Std.TreeMap.mem_iff_isSome_getElem?.mp (Std.TreeMap.contains_iff_mem.mp had))
      rw [execsEq,Std.TreeMap.contains_iff_mem,Std.TreeMap.mem_iff_isSome_getElem?,
        Std.TreeMap.getElem?_filter',hw]
      simp [kb,other]

/-- Clearing the selection removes the three checks on the running task. -/
theorem Facts.idle {k : KernelData} {child} (old : Facts k child) : Facts {k with current := none} child := by
  let u : KernelData := {k with current := none}
  refine ⟨old.domain.of_domains (u := u) (fun _ mem => mem) (fun _ mem => mem), ?_, ?_, ?_,
    old.parents.of_processes rfl, old.leaders.of_tables rfl, old.noNotification,
    old.initParent.of_processes rfl, old.waits.of_tasks rfl⟩
  · have valid := old.tasks
    unfold KernelData.tasksValid at valid ⊢
    simp only [Bool.and_eq_true] at valid
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, valid.1.2⟩, valid.2⟩
  · have valid := old.groups
    unfold KernelData.processesValid at valid ⊢
    simp only [Bool.and_eq_true] at valid ⊢
    exact ⟨⟨⟨valid.1.1.1, valid.1.1.2⟩, by change k.notifyingChild.all _ = true; rw [old.noNotification]; rfl⟩, valid.2⟩
  · intro call
    exact nomatch call.selected

/-- Advancing the exit work of a resource-holding task clears the CPU selection. -/
theorem Facts.advanceExitWork {k : KernelData} {child tid task work} (old : Facts k child)
    (found : k.task? tid = some task) (phase : task.phase = .exiting work)
    (held : task.holdsResources = true) (next : Task.ExitWork) :
    Facts {k.modifyTask tid (fun t => {t with phase := .exiting next}) with current := none} child := by
  let edit (t : Task) := {t with phase := Task.Phase.exiting next}
  have stage : Staged k (k.modifyTask tid edit) := by
    apply (Staged.refl old.tasks).modifyTask
    · intro t b atTask _ row
      cases Option.some.inj (atTask.symm.trans found)
      exact ⟨row.process, row.space, row.fileTable, row.fsContext, fun _ => row.resources held,
        row.rseq, row.notify, (fun h => Task.Phase.noConfusion h), fun _ _ h => Task.Phase.noConfusion h⟩
    · intro t b atTask _ _ exec
      cases Option.some.inj (atTask.symm.trans found)
      rw [phase] at exec
      contradiction
  exact stage.idle.facts old.idle rfl (fun _ h => h) (fun _ h _ => h)

theorem Facts.groupExit {k : KernelData} {child : Option Tid} (old : Facts k child) (pid : ProcessId)
    (proc : Process) (status : ExitStatus) (members : List (Tid × Task))
    (snapshot : ∀ x ∈ members, k.task? x.1 = some x.2 ∧ x.2.phase ≠ .exec)
    (calm : ∀ tid t, k.task? tid = some t → t.process = pid → t.phase ≠ .exec) :
    Facts (startGroupExitMembers k pid proc status members) child :=
  groupExitFromIdle old.idle pid proc status members snapshot calm

end ProvableZdr.Gate.Proof.Procs
