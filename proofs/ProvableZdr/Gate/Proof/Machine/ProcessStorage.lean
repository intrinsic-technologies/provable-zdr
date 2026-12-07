import ProvableZdr.Gate.Proof.Machine.ProcessResourceTables

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Without pending execs, process validity is independent of the inode metadata and backing. -/
theorem HandlerState.fileSystem {k : KernelData} {child} (h : HandlerState child k)
    (fs : FileSystem) (backing := k.backing) :
    HandlerState child {k with fileSystem := fs, backing} := by
  have noExec : k.pendingExecs.toList = [] := List.isEmpty_iff.mp (by
    rw [Std.TreeMap.isEmpty_toList, h.empty])
  have f := h.facts
  refine ⟨⟨f.domain.of_domains (fun _ m => m) (fun _ m => m), ?_, f.groups,
    f.fork.of_tables rfl rfl rfl, f.parents.of_processes rfl, f.leaders.of_tables rfl,
    f.noNotification, f.initParent.of_processes rfl, f.waits.of_tasks rfl⟩,
    ⟨h.noKvm.files, h.noKvm.vms⟩, ⟨h.ready.root, h.ready.init, h.ready.actions⟩, h.empty⟩
  have tasks : ({k with fileSystem := fs, backing} : KernelData).task? = k.task? := funext fun _ => rfl
  simpa only [KernelData.tasksValid, KernelData.currentTask?, tasks, KernelData.task?, KernelData.process?,
    KernelData.onlyThread, KernelData.taskWaitValid, noExec, List.all_nil] using f.tasks

private theorem fill {k : KernelData} {child} (h : HandlerState child k) (file : FileId) (indices : List Nat) :
    HandlerState child (k.fillHoles file indices) := by
  induction indices generalizing k with
  | nil => exact h
  | cons i tail ih =>
    unfold KernelData.fillHoles
    rw [List.foldl_cons]
    apply ih
    repeat' first | exact h | exact h.fileSystem _ _ | split

theorem HandlerState.syncFile {k : KernelData} {child} (h : HandlerState child k) (file : FileId) :
    HandlerState child (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact h
  · split
    · apply (fill h file _).resourceTables
      intro tid t _ _ before
      simpa only [Std.TreeMap.contains_map] using before
    · exact fill h file _

theorem HandlerState.truncateContents {k : KernelData} {child} (h : HandlerState child k) (file size) :
    HandlerState child (k.truncateFileContents file size) := by
  unfold KernelData.truncateFileContents
  split <;> first | exact h | exact (h.fileSystem _ _).syncFile _

theorem HandlerState.truncateFile {k : KernelData} {child} (h : HandlerState child k) (file size cred) :
    HandlerState child (k.truncateFile file size cred) := by
  unfold KernelData.truncateFile
  split <;> first | exact h | exact (h.truncateContents _ _).fileSystem _

end ProvableZdr.Gate.Proof.Procs
