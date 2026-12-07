import ProvableZdr.Llama2c.RunState.KernelPath

namespace ProvableZdr.Llama2c.RunState.Machine
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio

theorem appendKernelPath {a b c} (before : KernelPath a b) (after_ : KernelPath b c) : KernelPath a c := by
  induction after_ with
  | refl => exact before
  | stores _ edit ih => exact ih.stores edit
  | returned _ post ih => exact ih.returned post

/-- Observer-facing file properties at the builder return use the actual
    allocator history. Expiring a timerfd preserves ordinary file targets. -/
theorem filesOnPath {a b : KernelData} (path : KernelPath a b) :
    b.currentFileTable? = a.currentFileTable? ∧ FileMappingsKept a b ∧
    ∀ {id opened}, a.openFiles.openFiles.get? id = some opened → StaticTarget opened.target →
      b.openFiles.openFiles.get? id = some opened := by
  induction path with
  | refl => exact ⟨rfl,FileMappingsKept.of_mappings (fun _ => rfl),fun found _ => found⟩
  | stores _ edit ih =>
    obtain ⟨back,rfl⟩ := edit.eq
    exact ih
  | returned _ post ih =>
    refine ⟨post.frame.currentFileTable.trans ih.1,ih.2.1.trans post.fileMappings,?_⟩
    intro id opened found target
    exact post.frame.kernel.openFile_static (ih.2.2 found target) target

theorem descriptorOnPath {a b : KernelData} (path : KernelPath a b) {fd inode}
    (file : DescriptorIs a fd (.file inode)) : DescriptorIs b fd (.file inode) := by
  obtain ⟨tab,e,o,table,entry,at_,target⟩ := file
  obtain ⟨same,_,keep⟩ := filesOnPath path
  exact ⟨tab,e,o,same.trans table,entry,keep at_ (.inl ⟨inode,target⟩),target⟩

theorem unmappedOnPath {a b : KernelData} (path : KernelPath a b) {inode}
    (before : ∀ x mp pg, (Memory.space a).mappingAt? x=some mp → mp.kind.filePage?=some pg → pg.file≠inode) :
    ∀ x mp pg, (Memory.space b).mappingAt? x=some mp → mp.kind.filePage?=some pg → pg.file≠inode := by
  intro x mp pg present file
  obtain ⟨old,there,page⟩ := (filesOnPath path).2.1 x mp pg present file
  exact before x old pg there page

end ProvableZdr.Llama2c.RunState.Machine
