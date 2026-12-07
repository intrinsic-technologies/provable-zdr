import ProvableZdr.Gate.Proof.Sub.MTruncate.PendingSpaces

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.PendingSpaces
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.KernelStop Fields.File7

/-- An open can be pending before a model inode exists. Truncation then visits no space. -/
theorem keeps_of_absent {k : KernelData} (absent : k.fileSystem.contents.get? 7 = none) :
    VM.TruncateKeepsSpaces k 7 := by
  apply (VM.truncateKeepsSpaces_iff k 7).2
  simp only [KernelData.truncateFileContents, absent]

/-- PID 1's own space at a source with a populated model inode. -/
theorem parent_of_known {s : KernelState} (mi : MachineInv s) {size pages}
    (known : s.external.fileSystem.contents.get? 7 = some (.known size pages)) :
    OmitsModel s.external ⟨0⟩ :=
  (mi.file7.vm size pages known).pid1Unmapped

/-- A failed wait can leave a child identifier outstanding after its task is gone. -/
theorem no_child_tasks {h s w} (inv : Invariant installed h s w)
    (gone : ∀ t, outstandingChild h = some t → s.external.task? t = none) :
    ∀ tid task, tid ≠ pid1 → s.external.task? tid ≠ some task := by
  intro tid task other found
  have present := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  have tracked := (inv.endpoint.refined.lifetime.domain.task tid present).resolve_left other
  rw [gone tid tracked.symm] at found
  contradiction

end ProvableZdr.Gate.Proof.Sub.MTruncate.PendingSpaces
