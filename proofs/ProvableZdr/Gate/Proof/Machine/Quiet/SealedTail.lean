import ProvableZdr.Gate.Proof.Machine.Quiet.Footprint
import ProvableZdr.Gate.Proof.Sub.KfFields.TailAliases

/-! # Sealed file pages are never writable in place

Under `FilePagesSealed`, a mapping that names a file's backing page still shows the file
(`FilePagesSealed.views`), so its page permissions drop write. In particular no task maps an
inode-7 tail page writably (`TailAliases.Excluded`). -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A page named by a file's known contents is one of the file system's pages. -/
theorem file_page_mem {k : KernelData} {file : FileId} {size : Nat}
    {pages : Std.TreeMap Nat BackingStore.PageId compare} {i pb : Nat}
    (found : k.fileSystem.contents.get? file = some (.known size pages))
    (row : pages[i]? = some pb) : pb ∈ k.fileSystem.pages := by
  unfold FileSystem.pages
  refine List.mem_flatMap.mpr ⟨⟨file, .known size pages⟩, ?_, ?_⟩
  · rw [Std.TreeMap.get?_eq_getElem?] at found
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  · exact List.mem_map.mpr ⟨⟨i, pb⟩, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row, rfl⟩

end ProvableZdr.Gate.Proof.Quiet
