import LinuxUserProofs.VM.OpenFresh

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenLookup
open LinuxUser

theorem freshOpenFileUnused (k : KernelData) : k.freshOpenFile ∉ k.openFileIdsInUse :=
  LinuxUserProofs.VM.freshOpenFile_unused k

/-- Every key in the description table is included in the allocator's used set. -/
theorem descriptionInUse {k : KernelData} {id f}
    (found : k.openFiles.openFiles.get? id=some f) : id ∈ k.openFileIdsInUse :=
  LinuxUserProofs.VM.mem_openFileIdsInUse k (.inl ⟨f, found⟩)

/-- The ID selected by the actual allocator is absent from the description
table, even when the search cursor itself names an existing description. -/
theorem freshDescription (k : KernelData) : k.openFiles.openFiles.get? k.freshOpenFile=none :=
  LinuxUserProofs.VM.freshOpenFile_get? k

end ProvableZdr.Llama2c.Musl.Stdio.OpenLookup
