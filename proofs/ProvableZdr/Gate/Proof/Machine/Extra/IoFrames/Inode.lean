import ProvableZdr.Gate.Proof.Files.ModelOpenKernel

/-! The metadata and contents rows outside the inode named by a regular-file operation. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.Inode
open LinuxUser

def Away (file : FileId) (a b : FileSystem) : Prop :=
  ∀ i, i ≠ file → b.metadata.get? i = a.metadata.get? i ∧ b.contents.get? i = a.contents.get? i

theorem Away.refl (file : FileId) (fs : FileSystem) : Away file fs fs :=
  fun _ _ => ⟨rfl, rfl⟩

theorem Away.trans {file a b c} (one : Away file a b) (two : Away file b c) : Away file a c :=
  fun i ne => ⟨(two i ne).1.trans (one i ne).1, (two i ne).2.trans (one i ne).2⟩

theorem setContents (fs : FileSystem) (file : FileId) (c : FileContents) :
    Away file fs (fs.setContents file c) := by
  intro i ne
  refine ⟨rfl, ?_⟩
  change (fs.contents.insert file c)[i]? = fs.contents[i]?
  rw [Std.TreeMap.getElem?_insert]
  split <;> first | rfl | exact (ne (Nat.compare_eq_eq.mp (by assumption)).symm).elim

theorem create (fs : FileSystem) (parent : FileId) (name : List UInt8) (md : FileMetadata) (file : FileId) :
    Away file fs (fs.createRegular parent name md file) := by
  intro i ne
  refine ⟨?_, Files.ModelOpen.createRegular_other _ _ _ _ ne.symm⟩
  change (fs.metadata.insert file md)[i]? = fs.metadata[i]?
  rw [Std.TreeMap.getElem?_insert]
  split <;> first | rfl | exact (ne (Nat.compare_eq_eq.mp (by assumption)).symm).elim

theorem fill (k : KernelData) (file : FileId) (indices : List Nat) :
    Away file k.fileSystem (k.fillHoles file indices).fileSystem := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun k' : KernelData => Away file k.fileSystem k'.fileSystem)
    _ _ (Away.refl _ _)
  intro acc prev i _
  split <;> try exact prev
  split <;> try exact prev
  exact prev.trans (setContents _ _ _)

theorem sync (k : KernelData) (file : FileId) :
    Away file k.fileSystem (k.syncFile file).fileSystem := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact .refl _ _
  · generalize (k.spaces.foldl _ _) = indices
    split <;> exact fill k file indices

theorem truncateContents (k : KernelData) (file : FileId) (size : Nat) :
    Away file k.fileSystem (k.truncateFileContents file size).fileSystem := by
  unfold KernelData.truncateFileContents
  split
  · exact .refl _ _
  · exact (setContents _ _ _).trans (sync _ _)

theorem removePrivileges (k : KernelData) (file : FileId) (creds : Credentials) :
    Away file k.fileSystem (k.removeFilePrivileges file creds).fileSystem := by
  intro i ne
  refine ⟨?_, rfl⟩
  change (k.fileSystem.metadata.modify file _)[i]? = k.fileSystem.metadata[i]?
  rw [Std.TreeMap.getElem?_modify]
  split <;> first | rfl | exact (ne (Nat.compare_eq_eq.mp (by assumption)).symm).elim

theorem truncate (k : KernelData) (file : FileId) (size : Nat) (creds : Credentials) :
    Away file k.fileSystem (k.truncateFile file size creds).fileSystem := by
  unfold KernelData.truncateFile
  split
  · exact .refl _ _
  · exact (truncateContents k file size).trans (removePrivileges _ _ creds)

theorem write (k : KernelData) (file : FileId) (pos : Nat) (bytes : List UInt8) :
    Away file k.fileSystem (k.writeFile file pos bytes).fileSystem := by
  unfold KernelData.writeFile
  repeat' first
    | exact .refl _ _
    | exact setContents _ _ _
    | exact (setContents _ _ _).trans (sync _ _)
    | split

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.Inode
