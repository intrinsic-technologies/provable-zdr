import ProvableZdr.Gate.Proof.MachineProcs
import ProvableZdr.Gate.Proof.Invariant
import LinuxUserProofs.Instructions.Syscall

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Updating an existing task changes neither membership bound. -/
theorem set_existing {k : KernelData} {id child current} (domain : ProcessDomain k child)
    (found : k.task? id = some current) (next : Task) : ProcessDomain (k.setTask id next) child := by
  apply domain.of_domains (u := k.setTask id next) _ (fun _ mem => mem)
  intro tid mem
  change tid ∈ k.tasks.insert id next at mem
  rcases Std.TreeMap.mem_insert.mp mem with same | prior
  · obtain rfl : id = tid := Std.LawfulEqCmp.eq_of_compare same
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  · exact prior

/-- Fork gives the new group the PID-1 parent. Existing rows keep theirs. -/
theorem fork_parents {k u : KernelData} (old : ChildParents k) {id : Tid} {p : Process}
    (groups : u.processes = k.processes.insert id.toProcessId p) (parent : p.parentThread = some pid1) :
    ChildParents u := by
  intro key group found other
  simp only [KernelData.process?,groups,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert] at found
  split at found
  · cases Option.some.inj found
    exact parent
  · exact old key group found other

theorem leaders_set {k : KernelData} {id : Tid} {t : Task} (old : TaskLeaders k)
    (lead : t.process = id.toProcessId) : TaskLeaders (k.setTask id t) := by
  intro key task found
  rw [task?_setTask] at found
  split at found
  · rename_i same
    subst key
    cases Option.some.inj found
    exact lead
  · exact old key task found

end ProvableZdr.Gate.Proof.Procs
