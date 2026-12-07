import ProvableZdr.Gate.Proof.ImageLayout
import ProvableZdr.Gate.Proof.ParentProcess
import ProvableZdr.Gate.LinuxLemmas.Valid
import LinuxUserProofs.VM.Decisions

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The optional PID bounds both kernel tables. After its thread exits, the
child group can remain present until the parent consumes its wait status. -/
structure ProcessDomain (k : KernelData) (child : Option Tid) : Prop where
  task : ∀ tid ∈ k.tasks, tid = pid1 ∨ some tid = child
  group : ∀ pid ∈ k.processes, pid = .namespaceInit ∨ some pid = child.map Tid.toProcessId

namespace ProcessDomain

private theorem sameGroup {a b : ProcessId} (eq : compare a b = .eq) : a = b := by
  cases a with | mk a =>
    cases b with | mk b =>
      simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
      exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)

theorem initial {s} (layout : Control.ImageLayout [] s) : ProcessDomain s.external none := by
  obtain ⟨arg, config, choice, _, initial, _⟩ := layout.source
  change s = Loader.build P Qemu.image arg config choice pid1 at initial
  rw [initial]
  constructor
  · intro tid mem
    obtain ⟨t, found⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp mem)
    exact .inl (VM.build_only Qemu.image arg config choice pid1 none tid t found)
  · intro pid mem
    change pid ∈ (∅ : Std.TreeMap ProcessId Process).insert pid1.toProcessId _ at mem
    rcases Std.TreeMap.mem_insert.mp mem with equal | empty
    · exact .inl (sameGroup equal).symm
    · simp at empty

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : ProcessDomain s.external none :=
  initial (Control.ImageLayout.boot loaded)

/-- Frame both domains across changes of task or process values. -/
theorem of_domains {k u c} (old : ProcessDomain k c)
    (tasks : ∀ t, t ∈ u.tasks → t ∈ k.tasks)
    (groups : ∀ p, p ∈ u.processes → p ∈ k.processes) : ProcessDomain u c :=
  ⟨fun t found => old.task t (tasks t found), fun p found => old.group p (groups p found)⟩

/-- The two table insertions of the successful fork branch. The caller's row is updated in
place (`copy_process` clears its `PF_NPROC_EXCEEDED`), which keeps the task keys. -/
theorem fork {k u} (old : ProcessDomain k none) (child : Tid) (t : Task) (p : Process)
    {owner : Tid} {f : Task → Task}
    (tasks : u.tasks = (k.tasks.modify owner f).insert child t)
    (groups : u.processes = k.processes.insert child.toProcessId p) : ProcessDomain u (some child) := by
  constructor
  · intro id h
    rw [tasks, Std.TreeMap.mem_insert] at h
    rcases h with same | prior
    · exact .inr (congrArg some (Std.LawfulEqCmp.eq_of_compare same).symm)
    · exact .inl (by simpa using old.task id (Std.TreeMap.mem_modify.mp prior))
  · intro id h
    rw [groups, Std.TreeMap.mem_insert] at h
    rcases h with same | prior
    · exact .inr (congrArg some (sameGroup same).symm)
    · exact .inl (by simpa using old.group id prior)

/-- The actual kernel update on the collecting wait4 path. Erasing the group
alone cannot remove the child's task; the exit path supplies its absence. -/
theorem waited {k child} (old : ProcessDomain k (some child)) (departed : child ∉ k.tasks)
    (parent : ProcessId) (usage : Process → Process) :
    ProcessDomain ((k.reapProcess child.toProcessId).modifyProcess parent usage) none := by
  constructor
  · intro id mem
    have prior : id ∈ k.tasks := Std.TreeMap.mem_map.mp mem
    rcases old.task id prior with init | childId
    · exact .inl init
    · exact (departed ((Option.some.inj childId) ▸ prior)).elim
  · intro id mem
    have present := Std.TreeMap.mem_erase.mp (Std.TreeMap.mem_modify.mp mem)
    rcases old.group id present.2 with init | childId
    · exact .inl init
    · have eq : id = child.toProcessId := Option.some.inj childId
      exact (present.1 (eq ▸ Std.ReflCmp.compare_self)).elim

/-- In consistent kernel tables a leader with a waitable exit status has no
task entry. The process still exists so wait4 can select its status. -/
theorem departed {k : KernelData} {pid : ProcessId} {p : Process}
    (tasks : k.tasksValid = true) (groups : k.processesValid = true)
    (found : k.process? pid = some p) (zombie : p.exitStatus.isSome = true) :
    pid.leaderTid ∉ k.tasks := by
  intro mem
  obtain ⟨leader, lookup⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp mem)
  have actual : k.task? pid.leaderTid = some leader := lookup
  simp only [KernelData.tasksValid, Bool.and_eq_true] at tasks
  simp only [KernelData.processesValid, Bool.and_eq_true] at groups
  have validTask := List.all_eq_true.mp tasks.2 (pid.leaderTid, leader)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr lookup)
  letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨sameGroup⟩
  have validGroup := List.all_eq_true.mp groups.2 (pid,p)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true] at validTask validGroup
  have leads : leader.process = pid := by
    have check := validGroup.1.1.2
    simp only [actual, Bool.and_eq_true] at check
    exact beq_iff_eq.mp check.1
  obtain ⟨q, entry, live⟩ := (Option.any_eq_true _ _).mp validTask.1.1.1.1.1.2
  rw [leads, found] at entry
  obtain rfl := Option.some.inj entry
  cases h : p.exitStatus <;> simp [h] at zombie live

theorem onlyTask {s : KernelState} (domain : ProcessDomain s.external none) : VM.OnlyTask s pid1 := by
  intro tid t found
  exact (domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_right (by simp)

theorem allGroupsLive {k} (domain : ProcessDomain k none) (init : Pid1ProcessFacts k)
    {pid p} (found : k.process? pid = some p) : p.exitStatus = none := by
  obtain ⟨group, present, _, live, _⟩ := init.group
  have same := domain.group pid (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
  obtain rfl : pid = .namespaceInit := same.resolve_right (by simp)
  obtain rfl := Option.some.inj (present.symm.trans found)
  simp [Process.exitStatus, live]

theorem noExternalZombie {k} (domain : ProcessDomain k none) (init : Pid1ProcessFacts k) :
    VM.NoExternalZombie k := by
  intro pid p found
  simp [domain.allGroupsLive init found]

end ProcessDomain
end ProvableZdr.Gate.Proof
