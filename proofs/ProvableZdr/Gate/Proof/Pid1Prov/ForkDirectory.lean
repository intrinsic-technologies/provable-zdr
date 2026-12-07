import ProvableZdr.Gate.Proof.Pid1Prov.ForkIssue
import ProvableZdr.Gate.Proof.MachineProcsForkTables
import ProvableZdr.Gate.Proof.Files.History
import ProvableZdr.Gate.Proof.Files.GeneratedFrame
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContexts

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserPrelude

private theorem fsCompare (a b : FsContextId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare,instOrdFsContextId.ord]

local instance : Std.TransCmp (compare : FsContextId → FsContextId → Ordering) where
  eq_swap := by intros; simp only [fsCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by intros; simp only [fsCompare] at *; exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

/-- Root membership of every allocated filesystem context. Fork copies a context and
task teardown may erase one. Neither operation needs an identity for the next child. -/
def RootDirectories (k : KernelData) : Prop :=
  ∀ id fs, k.fsContext? id = some fs → fs.currentDirectory = 0

/-- The parent holds the filesystem context named by its pending fork. Only the directory
value needs history; task/context existence follows from the source machine's task table. -/
theorem rootCwd_at_fork_of_table {h s} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (roots : RootDirectories s.external) :
    ∃ task fs, s.external.task? pid1 = some task ∧
      s.external.fsContext? task.fsContext = some fs ∧ fs.currentDirectory = 0 := by
  have parent : s.external.task? pid1 = some call.task := Option.get_mem call.present
  have held : call.task.holdsResources = true := by
    simp [Task.holdsResources,Task.exitWork,Cleanup.phase_of_pending call]
  obtain ⟨_,facts⟩ := src.machine.procs
  have valid := facts.tasks
  unfold KernelData.tasksValid at valid
  have mem : (pid1,call.task) ∈ s.external.tasks.toList :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr parent
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 _ mem
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',held,Bool.true_eq_false,false_or] at row
  have contains := row.1.1.1.1.2.2
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at contains
  obtain ⟨fs,found⟩ := Option.isSome_iff_exists.mp contains
  exact ⟨_,fs,parent,found,roots _ fs found⟩

end ProvableZdr.Gate.Proof.Pid1Prov
