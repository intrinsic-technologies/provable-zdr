import ProvableZdr.Gate.Proof.MachineProcs

/-! Validity of the task and process tables across a kernel update described row by row.
Unlike `MachineProcsRows`, the new row need not read the same: it may drop a wait, an exec
or its resources, as an exiting task does. -/

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- What the row check of `tasksValid` needs from the row that a new task row replaces. -/
structure RowRefines (a b : Task) : Prop where
  process : a.process = b.process
  space : a.space = b.space
  fileTable : a.fileTable = b.fileTable
  fsContext : a.fsContext = b.fsContext
  resources : a.holdsResources = true → b.holdsResources = true
  rseq : a.rseq.all RseqRegistration.valid = true
  notify : (!a.rseqNotify || a.rseq.isSome) = true
  exec : a.phase = .exec → b.phase = .exec
  blocked : ∀ e w, a.phase = .blocked e w → ∃ e', b.phase = .blocked e' w

/-- Task validity of an idle successor whose rows refine the source rows. -/
theorem tasksValid_refine {k u : KernelData} (valid : k.tasksValid = true)
    (idle : u.current = none)
    (rows : ∀ key a, u.task? key = some a → ∃ b, k.task? key = some b ∧ RowRefines a b)
    (live : ∀ pid, (k.process? pid).any (·.exitStatus.isNone) = true →
      (u.process? pid).any (·.exitStatus.isNone) = true)
    (spaces : ∀ id, k.spaces.contains id = true → u.spaces.contains id = true)
    (fileTables : ∀ id, k.fileTables.contains id = true → u.fileTables.contains id = true)
    (fsContexts : ∀ id, k.fsContexts.contains id = true → u.fsContexts.contains id = true)
    (execs : ∀ x, x ∈ u.pendingExecs.toList → x ∈ k.pendingExecs.toList)
    (execKept : ∀ tid, k.pendingExecs.contains tid = true →
      (u.task? tid).any (·.phase == .exec) = true → u.pendingExecs.contains tid = true)
    (execRows : ∀ x, x ∈ u.pendingExecs.toList → (k.task? x.1).any (·.phase == .exec) = true →
      (u.task? x.1).any (·.phase == .exec) = true)
    (metadata : ∀ f, k.fileSystem.metadata.contains f = true → u.fileSystem.metadata.contains f = true)
    (waits : ∀ w, k.taskWaitValid w = true → u.taskWaitValid w = true) :
    u.tasksValid = true := by
  unfold KernelData.tasksValid KernelData.currentTask? at valid ⊢
  simp only [Bool.and_eq_true] at valid
  obtain ⟨⟨_,oldExecs⟩,oldRows⟩ := valid
  have oldExecs := List.all_eq_true.mp oldExecs
  have oldRows := List.all_eq_true.mp oldRows
  simp only [idle,Option.all_none,Option.bind_none,Bool.true_and,Bool.and_eq_true]
  refine ⟨?_,?_⟩
  · apply List.all_eq_true.mpr
    rintro ⟨tid,work⟩ mem
    have old := oldExecs (tid,work) (execs _ mem)
    simp only [Bool.and_eq_true] at old ⊢
    exact ⟨List.all_eq_true.mpr fun f h => metadata f (List.all_eq_true.mp old.1 f h),execRows _ mem old.2⟩
  · apply List.all_eq_true.mpr
    rintro ⟨key,a⟩ mem
    have found : u.task? key = some a := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    obtain ⟨b,before,r⟩ := rows key a found
    have old := oldRows (key,b) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr before)
    simp only [Bool.and_eq_true] at old ⊢
    obtain ⟨⟨⟨⟨⟨⟨range,alive⟩,res⟩,inExec⟩,_⟩,_⟩,wait⟩ := old
    refine ⟨⟨⟨⟨⟨⟨range,?_⟩,?_⟩,?_⟩,r.rseq⟩,r.notify⟩,?_⟩
    · rw [r.process]
      exact live _ alive
    · cases ha : a.holdsResources with
      | false => simp
      | true =>
        rw [r.resources ha] at res
        simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true] at res ⊢
        rw [r.space,r.fileTable,r.fsContext]
        exact ⟨⟨spaces _ res.1.1,fileTables _ res.1.2⟩,fsContexts _ res.2⟩
    · by_cases isExec : a.phase = .exec
      · rw [r.exec isExec] at inExec
        have had : k.pendingExecs.contains key = true := by simpa using inExec
        have now := execKept key had (by rw [found]; simp [isExec])
        simp [now]
      · simp [isExec]
    · cases pa : a.phase with
      | blocked e w =>
        obtain ⟨e',pb⟩ := r.blocked e w pa
        rw [pb] at wait
        exact waits w wait
      | _ => rfl

private theorem groupEq {a b : ProcessId} (eq : compare a b = .eq) : a = b := by
  cases a with | mk a =>
    cases b with | mk b =>
      simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
      exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)

local instance : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨groupEq⟩

/-- What the row check of `processesValid` needs from the record a new one replaces. -/
structure ProcRefines (a b : Process) : Prop where
  exitedLeader : a.exitedLeader = b.exitedLeader
  parentThread : a.parentThread = b.parentThread
  exit : b.exitStatus.isSome = true → a.exitStatus.isSome = true
  groupExit : b.groupExit.isSome = true → a.groupExit.isSome = true

theorem process_rows {α : Type} {k u : KernelData} (project : ProcessId × Process → α)
    (same : ∀ q, (u.process? q).map (fun p => project (q,p)) = (k.process? q).map (fun p => project (q,p))) :
    u.processes.toList.map project = k.processes.toList.map project := by
  let f := fun id p => project (id,p)
  have tables : (u.processes.map f).Equiv (k.processes.map f) := by
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro key
    rw [Std.TreeMap.getElem?_map,Std.TreeMap.getElem?_map]
    exact same key
  have values := congrArg (List.map Prod.snd) tables.toList_eq
  simpa [Std.TreeMap.toList_map,List.map_map,Function.comp_def,f] using values

local macro "pidIds" : term => `(LinuxUser.KernelData.pidIdentitiesValid)

theorem pidIds_congr {k u : KernelData}
    (ids : ∀ q, (u.process? q).map (·.pidIdentity) = (k.process? q).map (·.pidIdentity))
    (next : u.nextPidIdentity = k.nextPidIdentity) : pidIds u = pidIds k := by
  have lists := process_rows (fun x => x.2.pidIdentity) ids
  have fm (s : KernelData) : s.processes.toList.filterMap (fun (_, proc) => proc.pidIdentity) =
      (s.processes.toList.map (fun x => x.2.pidIdentity)).filterMap id := by
    rw [List.filterMap_map]
    exact congrArg (fun g => List.filterMap g s.processes.toList) (funext fun ⟨_,_⟩ => rfl)
  unfold LinuxUser.KernelData.pidIdentitiesValid
  simp only [fm,lists,next]

theorem proc_any {k u : KernelData}
    (taskProc : ∀ key, (u.task? key).map (·.process) = (k.task? key).map (·.process))
    (key : Tid) (f : ProcessId → Bool) :
    (u.task? key).any (fun t => f t.process) = (k.task? key).any (fun t => f t.process) := by
  have e := taskProc key
  cases hu : u.task? key with
  | none =>
    cases hk : k.task? key with
    | none => rfl
    | some b => rw [hu,hk] at e; exact absurd e (by simp)
  | some a =>
    cases hk : k.task? key with
    | none => rw [hu,hk] at e; exact absurd e (by simp)
    | some b =>
      rw [hu,hk] at e
      have same : a.process = b.process := Option.some.inj e
      simp only [Option.any_some]
      rw [same]

/-- Process validity of a successor with no parked notification, the same task groups, and
process records that refine the source records. -/
theorem processesValid_refine {k u : KernelData} (valid : k.processesValid = true)
    (quiet : u.notifyingChild = none)
    (taskProc : ∀ key, (u.task? key).map (·.process) = (k.task? key).map (·.process))
    (reaper : u.namespaceReaper = k.namespaceReaper)
    (ids : ∀ q, (u.process? q).map (·.pidIdentity) = (k.process? q).map (·.pidIdentity))
    (next : u.nextPidIdentity = k.nextPidIdentity)
    (records : ∀ pid a, u.process? pid = some a → ∃ b, k.process? pid = some b ∧ ProcRefines a b) :
    u.processesValid = true := by
  unfold KernelData.processesValid at valid ⊢
  simp only [Bool.and_eq_true] at valid ⊢
  obtain ⟨⟨⟨oldIds,oldInit⟩,_⟩,oldRows⟩ := valid
  have oldRows := List.all_eq_true.mp oldRows
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [pidIds_congr ids next]
    exact oldIds
  · have same : (u.task? u.namespaceReaper).any (fun t => t.process == .namespaceInit) =
        (k.task? k.namespaceReaper).any (fun t => t.process == .namespaceInit) := by
      rw [reaper]
      exact proc_any taskProc k.namespaceReaper (· == .namespaceInit)
    cases hu : u.process? .namespaceInit with
    | none => rfl
    | some a =>
      obtain ⟨b,before,r⟩ := records _ a hu
      rw [before] at oldInit
      simp only [Option.all_some,Bool.or_eq_true] at oldInit ⊢
      rcases oldInit with exiting | reaped
      · exact .inl (r.groupExit exiting)
      · exact .inr (same ▸ reaped)
  · rw [quiet]
    rfl
  · apply List.all_eq_true.mpr
    rintro ⟨pid,a⟩ mem
    have found : u.process? pid = some a := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    obtain ⟨b,before,r⟩ := records pid a found
    have old := oldRows (pid,b) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr before)
    simp only [Bool.and_eq_true] at old ⊢
    obtain ⟨⟨⟨range,leader⟩,members⟩,parents⟩ := old
    refine ⟨⟨⟨range,?_⟩,?_⟩,?_⟩
    · have lead := taskProc pid.leaderTid
      rw [r.exitedLeader]
      cases hu : u.task? pid.leaderTid with
      | none =>
        cases hk : k.task? pid.leaderTid with
        | none => rw [hk] at leader; exact leader
        | some y => rw [hu,hk] at lead; exact absurd lead (by simp)
      | some x =>
        cases hk : k.task? pid.leaderTid with
        | none => rw [hu,hk] at lead; exact absurd lead (by simp)
        | some y =>
          rw [hu,hk] at lead
          have same : x.process = y.process := Option.some.inj lead
          rw [hk] at leader
          dsimp only at leader ⊢
          rw [same]
          exact leader
    · simp only [Bool.or_eq_true] at members ⊢
      rcases members with exited | present
      · exact .inl (r.exit exited)
      · right
        obtain ⟨⟨key,y⟩,inside,group⟩ := List.any_eq_true.mp present
        have row : k.task? key = some y := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp inside
        have lead := taskProc key
        rw [row] at lead
        cases hu : u.task? key with
        | none => rw [hu] at lead; exact absurd lead (by simp)
        | some x =>
          rw [hu] at lead
          have same : x.process = y.process := Option.some.inj lead
          apply List.any_eq_true.mpr
          refine ⟨(key,x),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hu,?_⟩
          dsimp only at group ⊢
          rw [same]
          exact group
    · rw [r.parentThread]
      cases owner : b.parentThread with
      | none => rfl
      | some thread =>
        rw [owner] at parents
        simp only [Option.all_some] at parents ⊢
        have same : (u.task? thread).any (fun t => t.process != pid) =
            (k.task? thread).any (fun t => t.process != pid) := proc_any taskProc thread (· != pid)
        rw [same]
        exact parents

end ProvableZdr.Gate.Proof.Procs
