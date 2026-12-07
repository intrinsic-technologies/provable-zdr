import ProvableZdr.Gate.Proof.MachineInitParent
import ProvableZdr.Gate.Proof.MachineWaits

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A pending fork requires both physical tables to contain only PID 1. -/
def NoChildAtFork (k : KernelData) : Prop :=
  ∀ c : KernelData.PendingSyscall k pid1, k.pendingSyscall? pid1 = some c →
    Engine.syscallNumber c.entry.context = 57 → ProcessDomain k none

/-- Every process other than namespace init is a fork child of PID 1.
This includes a zombie until its wait status is consumed. -/
def ChildParents (k : KernelData) : Prop :=
  ∀ pid group, k.process? pid = some group → pid ≠ .namespaceInit → group.parentThread = some pid1

theorem ChildParents.of_singleton {k} (domain : ProcessDomain k none) : ChildParents k := by
  intro pid group found other
  have bound := domain.group pid (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
  exact (other (by simpa using bound)).elim

theorem ChildParents.of_processes {k u : KernelData} (old : ChildParents k)
    (groups : u.processes = k.processes) : ChildParents u := by
  intro pid group found other
  exact old pid group (by simpa only [KernelData.process?,groups] using found) other

/-- The gate creates processes with fork, each with its own leader TID. -/
def TaskLeaders (k : KernelData) : Prop :=
  ∀ id task, k.task? id = some task → task.process = id.toProcessId

theorem TaskLeaders.of_tables {k u : KernelData} (old : TaskLeaders k) (tasks : u.tasks = k.tasks) :
    TaskLeaders u := by
  intro id t found
  exact old id t (by simpa only [KernelData.task?,tasks] using found)

theorem TaskLeaders.of_singleton {k} (domain : ProcessDomain k none) (init : Pid1ProcessFacts k) :
    TaskLeaders k := by
  intro id t found
  have member : id ∈ k.tasks := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  obtain rfl : id = pid1 := by simpa using domain.task id member
  obtain ⟨parent,lookup,group,_,_⟩ := init.task
  cases Option.some.inj (lookup.symm.trans found)
  exact group

/-- The child index can come from an observed history or a state witness.
The pending-fork cut rules out a second child and a retained zombie group. -/
structure Facts (k : KernelData) (child : Option Tid) : Prop where
  domain : ProcessDomain k child
  tasks : k.tasksValid = true
  groups : k.processesValid = true
  fork : NoChildAtFork k
  parents : ChildParents k
  leaders : TaskLeaders k
  noNotification : k.notifyingChild = none
  initParent : InitParent k
  waits : GateWaits k

set_option maxRecDepth 8192 in
/-- The process and task tables at boot are valid for every successful release load. -/
theorem boot_tables {b s} (load : sBoot installed gateElf b = some s) :
    ProcessDomain s.external none ∧ s.external.tasksValid = true ∧ s.external.processesValid = true := by
  refine ⟨ProcessDomain.boot load,?_⟩
  obtain ⟨arg,config,choice,_,initial,_⟩ := (Control.ImageLayout.boot load).source
  change s = Loader.build P Qemu.image arg config choice pid1 at initial
  rw [initial]
  exact ⟨by rfl,by rfl⟩

theorem boot {b s} (load : sBoot installed gateElf b = some s) : Facts s.external none := by
  obtain ⟨domain,tasks,groups⟩ := boot_tables load
  obtain ⟨arg,config,choice,_,initial,_⟩ := (Control.ImageLayout.boot load).source
  have notification : s.external.notifyingChild = none := by
    change s = Loader.build P Qemu.image arg config choice pid1 at initial
    rw [initial]
    rfl
  have leaders := TaskLeaders.of_singleton domain (boot_pid1_process load).1
  exact ⟨domain,tasks,groups,fun _ _ _ => domain,ChildParents.of_singleton domain,
    leaders,notification,InitParent.of_singleton domain groups (leaders pid1), GateWaits.boot load⟩

/-- An existing non-init process identifies the unique child index. This works
after the thread has exited and only its group entry remains. -/
theorem domain_of_child_group {k : KernelData} {child : Option Tid} (facts : Facts k child)
    {id : Tid} {group : Process} (other : id ≠ pid1) (found : k.process? id.toProcessId = some group) :
    ProcessDomain k (some id) := by
  have member : id.toProcessId ∈ k.processes :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  rcases facts.domain.group id.toProcessId member with init | tracked
  · exact (other (congrArg ProcessId.leaderTid init)).elim
  · cases child with
    | none => contradiction
    | some tid =>
      have same := congrArg ProcessId.leaderTid (Option.some.inj tracked)
      change id = tid at same
      subst tid
      exact facts.domain

/-- Domain preservation at the fork reply uses the saved syscall number in
the source state. It needs no inspection of earlier fork or wait edges. -/
theorem before_fork {k child} (old : Facts k child) {c : KernelData.PendingSyscall k pid1}
    (found : k.pendingSyscall? pid1 = some c) (nr : Engine.syscallNumber c.entry.context = 57) :
    ProcessDomain k none := old.fork c found nr

/-- A change outside the task/process tables and scheduler selection keeps
the pending-fork guard, including its saved syscall number. -/
theorem NoChildAtFork.of_tables {k u : KernelData} (old : NoChildAtFork k)
    (tasks : u.tasks = k.tasks) (groups : u.processes = k.processes) (current : u.current = k.current) :
    NoChildAtFork u := by
  intro call _ number
  have lookup : u.task? pid1 = some call.task := Option.get_mem call.present
  have pending : call.task.phase.syscallEntry? = some call.entry := Option.get_mem call.pending
  have phase : call.task.phase = .syscall call.entry := by
    cases ph : call.task.phase <;> simp_all [Task.Phase.syscallEntry?]
  have atSource : k.task? pid1 = some call.task := by simpa only [KernelData.task?,tasks] using lookup
  obtain ⟨prior,found,_,entry⟩ := pendingSyscall?_of (current.symm.trans call.selected) atSource phase
  have alone := old prior found (by rw [entry]; exact number)
  exact alone.of_domains (fun _ mem => tasks ▸ mem) (fun _ mem => groups ▸ mem)

/-- An ordinary machine instruction can update any backing bytes. Both validity
checks, including the checks on blocked tasks, are independent of backing. -/
theorem backing_step {k u : KernelData} {child : Option Tid} {back : BackingStore}
    (frame : u = {k with backing := back}) (domain : ProcessDomain k child)
    (tasks : k.tasksValid = true) (groups : k.processesValid = true) :
    ProcessDomain u child ∧ u.tasksValid = true ∧ u.processesValid = true := by
  subst u
  exact ⟨domain.of_domains (fun _ m => m) (fun _ m => m),tasks,groups⟩

theorem Facts.backing {k u : KernelData} {child : Option Tid} {back : BackingStore}
    (old : Facts k child) (frame : u = {k with backing := back}) : Facts u child := by
  subst u
  obtain ⟨domain,tasks,groups⟩ := backing_step rfl old.domain old.tasks old.groups (back := back)
  exact ⟨domain,tasks,groups,old.fork.of_tables rfl rfl rfl,old.parents.of_processes rfl,
    old.leaders.of_tables rfl,old.noNotification,old.initParent.of_processes rfl, old.waits.of_tasks rfl⟩

end ProvableZdr.Gate.Proof.Procs
