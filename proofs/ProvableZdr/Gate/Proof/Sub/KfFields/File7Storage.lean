import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwnedResume
import ProvableZdr.Gate.Proof.Sub.KfFields.RetryStorage
import ProvableZdr.Gate.Proof.Files.MetadataResume

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs Fields.File7

/-- A retry can write user memory. Every allocated byte at or beyond the recorded
file length must retain its value, including bytes in any wholly out-of-range page. -/
def KeepsTailBytes (k u : KernelData) : Prop :=
  ∀ {size pages}, k.fileSystem.contents.get? 7 = some (.known size pages) →
    ∀ {q p}, size ≤ q → pages[q / BackingStore.pageSize]? = some p →
      u.backing.read p (q % BackingStore.pageSize) = k.backing.read p (q % BackingStore.pageSize)

private theorem old_file_target {a b : OpenTarget} (kept : TargetKept a b) (named : b = .file 7) :
    a = .file 7 := by
  rcases kept with same | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩
  · exact same.symm.trans named
  all_goals rw [named] at bad; contradiction

private theorem allocated_file_page {k : KernelData} (alloc : PageAlloc k)
    {size pages} (found : k.fileSystem.contents.get? 7 = some (.known size pages))
    {i p : Nat} (row : pages[i]? = some p) : p < k.backing.nextPage := by
  apply alloc.files p
  apply List.mem_flatMap.mpr
  refine ⟨(7, .known size pages), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, ?_⟩
  exact List.mem_map.mpr ⟨(i,p), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row, rfl⟩

/-- The retry frame gives the metadata, OFD origins, page allocation and live owners.
The remaining inputs concern the file tree, write limit, init VMAs and user-copy bytes. -/
theorem file7_resume_of_storage {s u tid answers es} (mi : MachineInv s)
    (owned : ModelMappingOwned s.external) (step : Engine.step P s (.resume tid answers) = .next u es)
    (contents : u.external.fileSystem.contents.get? 7 = s.external.fileSystem.contents.get? 7)
    (limits : Files.writerLimits u.external = Files.writerLimits s.external)
    (omits : OmitsModel s.external ⟨0⟩ → OmitsModel u.external ⟨0⟩)
    (bytes : KeepsTailBytes s.external u.external) : Files.File7 u.external := by
  have frame := KernelFrame.resume mi step
  have metaTable := (Files.MetaKept.resume step).metadata
  have owners := OwnerRetry.modelOwned_resume mi owned step
  refine ⟨by simpa only [metaTable] using mi.file7.metadata, ?_, ?_, limits ▸ mi.file7.limits, ?_⟩
  · intro md found
    rw [contents]
    exact mi.file7.metadataContents md (metaTable ▸ found)
  · intro id file md found target writes metadata
    obtain ⟨source, was, status, same⟩ := frame.files.opened id file found
    apply status.trans (mi.file7.ofd id source md was (old_file_target same target) _ (metaTable ▸ metadata))
    simpa only [OpenFile.Writable, OpenFile.hasFlag, status] using writes
  · intro size pages found
    have before := mi.file7.vm size pages (contents ▸ found)
    have parent := omits before.pid1Unmapped
    refine ⟨⟨fun row => allocated_file_page frame.pages.2 found row, before.layout.unique⟩,
      ?_, parent, owners.noMappings parent⟩
    intro q tail
    cases row : pages[q / BackingStore.pageSize]? with
    | none => exact VM.fileByte_of_hole _ row
    | some p =>
      rw [VM.fileByte_of_page _ row, bytes (contents ▸ found) tail row, ← VM.fileByte_of_page _ row]
      exact before.canonical q tail

/-- Only the physical tail bytes remain once the structural retry walk supplies
the filesystem, limits and address-space-zero frames. -/
theorem file7_resume_of_tail {h s w u tid answers es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (owned : ModelMappingOwned s.external) (step : Engine.step P s (.resume tid answers) = .next u es)
    (bytes : KeepsTailBytes s.external u.external) : Files.File7 u.external := by
  obtain ⟨filesystem,limits,init⟩ := file7_retry_storage inv mi step
  exact file7_resume_of_storage mi owned step (congrArg (fun fs => fs.contents.get? 7) filesystem) limits init bytes

end ProvableZdr.Gate.Proof.Sub.KfFields
