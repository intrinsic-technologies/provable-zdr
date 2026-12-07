import ProvableZdr.Gate.Proof.Files.WeightsFrame
import ProvableZdr.Gate.Proof.Files.WeightsHistory
import ProvableZdr.Gate.Proof.Files.WeightsEffect
import ProvableZdr.Gate.Contracts.CallSetup.Joint
import LinuxUserProofs.VM.FileWriteFrame

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Assemble the VM writer invariant at an unmapped checkpoint. Every other
known inode still has exactly its boot backing, below page 222. -/
theorem weights_writer_invariant {h s w size pages} (inv : Invariant installed h s w)
    (contents : s.external.fileSystem.contents.get? 7 = some (.known size pages))
    (fileMap : WeightsPageMap 222 pages) (layout : VM.FilePageLayout s.external.backing pages)
    (tailZero : ∀ q, size ≤ q → FileContents.byte pages s.external.backing q = 0)
    (mapped : ∀ sid space, s.external.space? sid = some space → ∀ a p, VM.backingPage space a = some p →
      VM.ApartFromFile s.external.backing pages p)
    (unmapped : VM.NoFileMappings s.external 7) : VM.FileWriteInvariant s.external 7 size pages := by
  refine ⟨contents,layout,tailZero,?_,mapped,unmapped⟩
  intro f ne n ps found i page cell
  have fixed := boot_file_contents_of_history inv.reached (fun e mem => (inv.edges e mem).files)
  have atBoot := (fixed f ne).symm.trans found
  have member : page ∈ (FileContents.known n ps).pages :=
    List.mem_map.mpr ⟨(i,page),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr cell,rfl⟩
  have bootPage : BootPage page := List.mem_flatMap.mpr
    ⟨(f,.known n ps),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr atBoot,member⟩
  have lo := boot_page_lt bootPage
  exact ⟨Nat.lt_of_lt_of_le lo (reached_weights_cursor inv),fun j same => (Nat.not_le_of_gt lo) (fileMap j page same).2⟩

/-- Base case for the checkpoint as actually created, including a create that
linked an empty inode before returning an error. -/
theorem weights_created_invariant {h s w} (inv : Invariant installed h s w)
    (contents : s.external.fileSystem.contents.get? 7 = some (.known 0 {}))
    (allocated : ∀ sid space, s.external.space? sid = some space → ∀ a p, VM.backingPage space a = some p →
      p < s.external.backing.nextPage) (unmapped : VM.NoFileMappings s.external 7) :
    VM.FileWriteInvariant s.external 7 0 {} := by
  apply weights_writer_invariant inv contents
  · intro i p found; contradiction
  · constructor <;> intros <;> contradiction
  · exact fun _ _ => rfl
  · exact fun sid sp vm a p hit => ⟨allocated sid sp vm a p hit,fun _ h => by contradiction⟩
  · exact unmapped

end ProvableZdr.Gate.Proof.Files
