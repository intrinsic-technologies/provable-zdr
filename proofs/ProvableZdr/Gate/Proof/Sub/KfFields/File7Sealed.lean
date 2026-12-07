import ProvableZdr.Gate.Proof.Sub.KfFields.File7Storage
import ProvableZdr.Gate.Proof.Sub.KfFields.TailSyncOrigin
import ProvableZdr.Gate.Proof.Machine.Quiet.Footprint

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A mapping of an inode-7 tail page covered by the file-page seal still shows its file. -/
theorem file7_tail_private_of_sealed {k : KernelData} (sealedPages : Quiet.FilePagesSealed k) :
    TailAliases.AtTail TailAliases.privateCache k := by
  intro size pages file q pb _tail entry tid task space _ vm addr m hit _offset backing
  have used : pb ∈ k.fileSystem.pages := List.mem_flatMap.mpr
    ⟨(7, .known size pages), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr file,
      List.mem_map.mpr ⟨(q / BackingStore.pageSize, pb), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr entry, rfl⟩⟩
  have shows := sealedPages.views task.space space vm _ m pb hit backing used
  cases kind : m.kind <;> cases state : m.fileState <;>
    simp_all [AddressSpace.Mapping.showsFile, TailAliases.privateCache, TailGrowth.privateFile]

/-- The reached file-page seal supplies the source byte exclusion for the complete retry walk. -/
theorem file7_resume_of_sealed {h s w u tid answers es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (owned : Fields.File7.ModelMappingOwned s.external) (sealedPages : Quiet.FilePagesSealed s.external)
    (step : Engine.step P s (.resume tid answers) = .next u es) : Files.File7 u.external :=
  file7_resume_of_tail inv mi owned step
    (file7_retry_tail_of_excluded mi (TailAliases.excluded_privateCache (file7_tail_private_of_sealed sealedPages)) step)

end ProvableZdr.Gate.Proof.Sub.KfFields
