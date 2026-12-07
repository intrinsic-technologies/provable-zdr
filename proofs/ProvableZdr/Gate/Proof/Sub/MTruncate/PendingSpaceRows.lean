import ProvableZdr.Gate.Proof.Sub.MTruncate.PendingSpaceCases
import ProvableZdr.Gate.Proof.Sub.MTruncate.ContentsRetry

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.PendingSpaces
open Spec Spec.Gate LinuxUser LinuxUserProofs Fields.File7

/-- The inode table may retain address spaces without a running task. For a
present inode, classify the ownership of the specific resident page. -/
theorem keeps_of_gone {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (captured : ModelContents s.external.fileSystem) (owned : ModelMappingOwned s.external)
    (gone : ∀ tid, outstandingChild h = some tid → s.external.task? tid = none) :
    VM.TruncateKeepsSpaces s.external 7 := by
  rcases captured with absent | ⟨size, pages, known⟩
  · exact keeps_of_absent absent
  apply keeps_of_unmapped
  rintro ⟨sid, sp⟩ member pair inside page tag file
  have row : s.external.space? sid = some sp := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  rcases owned sid sp row pair inside page tag file with rfl | ⟨tid, task, other, found, _, _⟩
  · exact parent_of_known mi known sp row pair inside page tag file
  · exact no_child_tasks inv gone tid task other found

/-- The I/O reply needs only these three projections of its current source. -/
theorem keeps_of_open {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (owned : ModelMappingOwned s.external)
    (exclude : ∀ {tid t}, outstandingChild h = some tid → s.external.task? tid = some t →
      ∀ ref : KernelData.PendingSyscall s.external pid1, (Engine.syscallNumber ref.entry.context).toNat ≠ 2)
    (call : KernelData.PendingSyscall s.external pid1) (nr : (Engine.syscallNumber call.entry.context).toNat = 2) :
    VM.TruncateKeepsSpaces s.external 7 := by
  apply keeps_of_gone inv mi (ModelContents.of_archive inv machines) owned
  intro tid tracked
  cases found : s.external.task? tid with
  | none => rfl
  | some t => exact (exclude tracked found call nr).elim

end ProvableZdr.Gate.Proof.Sub.MTruncate.PendingSpaces
