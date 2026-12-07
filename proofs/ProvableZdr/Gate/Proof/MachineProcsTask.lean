import ProvableZdr.Gate.Proof.MachineProcsFork

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Replacing one existing task preserves every projection that agrees
on the old and new row, including the order of the projected rows. -/
private theorem rows {α : Type} {k : KernelData} {tid : Tid} {old : Task}
    (found : k.task? tid = some old) (next : Task) (project : Tid × Task → α)
    (same : project (tid,next) = project (tid,old)) :
    ((k.setTask tid next).tasks.toList.map project) = k.tasks.toList.map project := by
  let f := fun id t => project (id,t)
  have tables : ((k.setTask tid next).tasks.map f).Equiv (k.tasks.map f) := by
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro key
    rw [Std.TreeMap.getElem?_map,Std.TreeMap.getElem?_map]
    change ((k.setTask tid next).task? key).map _ = (k.task? key).map _
    rw [task?_setTask]
    by_cases atKey : tid = key
    · subst key
      simp [found,f,same]
    · simp [atKey]
  have values := congrArg (List.map Prod.snd) tables.toList_eq
  simpa [Std.TreeMap.toList_map,List.map_map,Function.comp_def,f] using values

theorem all_rows_set {k : KernelData} {tid : Tid} {old : Task} (found : k.task? tid = some old)
    (next : Task) (test : Tid × Task → Bool) (same : test (tid,next) = test (tid,old)) :
    (k.setTask tid next).tasks.toList.all test = k.tasks.toList.all test := by
  have eq := congrArg (fun bs : List Bool => bs.all id) (rows found next test same)
  simpa [List.all_map] using eq

private theorem any_rows {k : KernelData} {tid : Tid} {old : Task} (found : k.task? tid = some old)
    (next : Task) (test : Tid × Task → Bool) (same : test (tid,next) = test (tid,old)) :
    (k.setTask tid next).tasks.toList.any test = k.tasks.toList.any test := by
  have eq := congrArg (fun bs : List Bool => bs.any id) (rows found next test same)
  simpa [List.any_map] using eq

private def userOrCall : Option SyscallEntry → Task.Phase
  | none => .user
  | some entry => .syscall entry

private theorem user_or_call_tasks {k : KernelData} {tid t source} (current : k.current = some tid)
    (found : k.task? tid = some t) (oldPhase : t.phase = userOrCall source) (target : Option SyscallEntry) :
    (k.setTask tid {t with phase := userOrCall target}).tasksValid = k.tasksValid := by
  let next := {t with phase := userOrCall target}
  let u := k.setTask tid next
  have newFound : u.task? tid = some next := by simp [u,task?_setTask]
  have contains : k.tasks.contains tid = true :=
    Std.TreeMap.contains_iff_mem.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
  have newContains : u.tasks.contains tid = true :=
    Std.TreeMap.contains_iff_mem.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some newFound))
  have exec (key : Tid) : (u.task? key).any (·.phase == .exec) = (k.task? key).any (·.phase == .exec) := by
    simp only [u,task?_setTask]
    split
    · rename_i same
      subst key
      rw [found]
      cases source <;> cases target <;> simp [next,oldPhase,userOrCall] <;> rfl
    · rfl
  change u.tasksValid = _
  unfold KernelData.tasksValid KernelData.currentTask?
  simp only [show u.current = some tid from current,current,Option.all_some,Option.bind_some,
    newContains,contains,newFound,found,next,oldPhase,Bool.true_and,exec]
  have noExec (p : Option SyscallEntry) : (userOrCall p != .exec) = true := by cases p <;> rfl
  cases source <;> cases target
  all_goals
    simp only [noExec,userOrCall,Bool.not_false,Bool.true_and,Bool.true_or]
    apply congrArg (fun b => _ && b)
    apply all_rows_set found next
    simp [next,oldPhase,userOrCall,Task.holdsResources,Task.exitWork] <;> rfl

/-- Issuing a SYSCALL preserves validity of the task table. -/
theorem syscall_tasks {k : KernelData} {tid t} (current : k.current = some tid)
    (found : k.task? tid = some t) (user : t.phase = .user) (entry : SyscallEntry) :
    (k.setTask tid {t with phase := .syscall entry}).tasksValid = k.tasksValid :=
  user_or_call_tasks current found (source := none) user (some entry)

/-- Restoring the user's phase at a syscall return also preserves task validity. -/
theorem return_tasks {k : KernelData} {tid t entry} (current : k.current = some tid)
    (found : k.task? tid = some t) (pending : t.phase = .syscall entry) :
    (k.setTask tid {t with phase := .user}).tasksValid = k.tasksValid :=
  user_or_call_tasks current found (source := some entry) pending none

theorem lookup_set {α : Type} {k : KernelData} {tid t next} (found : k.task? tid = some t)
    (key : Tid) (f : Option Task → α) (same : f (some next) = f (some t)) :
    f ((k.setTask tid next).task? key) = f (k.task? key) := by
  simp only [task?_setTask]
  split
  · rename_i sameKey
    subst key
    rw [found]
    exact same
  · rfl

/-- Process validity depends on the task's group, independently of the
user context or scheduling bookkeeping in its row. -/
theorem set_groups {k : KernelData} {tid t next} (found : k.task? tid = some t)
    (group : next.process = t.process) : (k.setTask tid next).processesValid = k.processesValid := by
  let u := k.setTask tid next
  have init (key : Tid) : (u.task? key).any (·.process == .namespaceInit) =
      (k.task? key).any (·.process == .namespaceInit) := lookup_set found key _ (by simp [group])
  have parent (key : Tid) (pid : ProcessId) : (u.task? key).any (·.process != pid) =
      (k.task? key).any (·.process != pid) := lookup_set found key _ (by simp [group])
  have members (pid : ProcessId) :
      u.tasks.toList.any (fun (_,task) => task.process == pid) =
      k.tasks.toList.any (fun (_,task) => task.process == pid) :=
    any_rows found next _ (by simp [group])
  change u.processesValid = _
  unfold KernelData.processesValid
  simp only [show u.namespaceReaper = k.namespaceReaper from rfl,
    show u.process? = k.process? from rfl,show u.processes = k.processes from rfl,
    init,parent,members]
  apply congrArg (fun b => _ && b)
  apply List.all_congr rfl
  rintro ⟨pid,p⟩
  dsimp only
  by_cases same : tid = pid.leaderTid
  · simp only [u,task?_setTask,← same,found,group,ite_true]
  · simp only [u,task?_setTask,ite_eq_right same]

theorem phase_groups {k : KernelData} {tid t} (found : k.task? tid = some t) (phase : Task.Phase) :
    (k.setTask tid {t with phase}).processesValid = k.processesValid :=
  set_groups found (next := {t with phase}) rfl

/-- Save a syscall for either task. Only the PID-1 fork number needs a
program-position fact about the child. Every other entry preserves the
current child witness even if the scheduler selected the child itself. -/
theorem syscall_issue_facts {k : KernelData} {tid t child} (old : Facts k child)
    (selected : k.current = some tid) (found : k.task? tid = some t) (user : t.phase = .user)
    (entry : SyscallEntry)
    (atFork : tid = pid1 → Engine.syscallNumber entry.context = 57 → ProcessDomain k none) :
    Facts (k.setTask tid {t with phase := .syscall entry}) child := by
  let next := {t with phase := Task.Phase.syscall entry}
  let u := k.setTask tid next
  refine ⟨set_existing old.domain found _,(syscall_tasks selected found user entry).trans old.tasks,
    (phase_groups found (.syscall entry)).trans old.groups,?_,old.parents.of_processes rfl,
    leaders_set old.leaders (show next.process = tid.toProcessId from old.leaders tid t found),
    old.noNotification,old.initParent.of_processes rfl,
    old.waits.setTask _ _ (fun _ _ h => by cases h)⟩
  intro call pending nr
  have curr : u.current = some tid := selected
  obtain rfl : tid = pid1 := Option.some.inj (curr.symm.trans call.selected)
  have row : u.task? pid1 = some next := by simp [u,task?_setTask]
  obtain ⟨saved,look,_,sameEntry⟩ := pendingSyscall?_of curr row (show next.phase = .syscall entry from rfl)
  cases Option.some.inj (look.symm.trans pending)
  rw [sameEntry] at nr
  exact set_existing (atFork rfl nr) found next

end ProvableZdr.Gate.Proof.Procs
