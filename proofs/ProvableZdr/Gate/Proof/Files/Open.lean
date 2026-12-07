import ProvableZdr.Gate.Proof.Network
import LinuxUserProofs.VM.KvmRelease

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

def createRequest := (Open.Arguments.mk 0x4070ef 0x800c1 0o444).toRequest

private theorem create_not_existing {k rs path file md}
    (found : Open.lookup k rs createRequest path = .existing file md) : False := by
  unfold Open.lookup at found
  simp only [show createRequest.pathOnly = false by decide +kernel,
    show createRequest.creates = true by decide +kernel,
    show createRequest.exclusive = true by decide +kernel, Bool.false_eq_true, Bool.and_self,
    ↓reduceIte] at found
  repeat first | contradiction | split at found

/-- All lasting effects of the release's creating open, including allocation
followed by a failed open callback. The inode number is selected by the kernel
choice, while the model identity is the kernel's own fresh file ID. -/
theorem create_choice_files (k : KernelData) (rs : Open.Resources)
    (choice : Open.Choice k rs createRequest) :
    let after := (Open.effect k rs createRequest choice).kernel
    after.backing = k.backing ∧ (after.fileSystem = k.fileSystem ∨
      ∃ path parent name dir inode,
        Open.prepare k rs createRequest = .ready path ∧
        Open.lookup k rs createRequest path = .creatable parent name dir ∧
        k.FreshInode dir.device inode ∧
        ∃ md : FileMetadata, md.kind = .regular ∧
          md.mode = creationMode dir rs.credentials 0o444 rs.fsContext.umask ∧
          md.owner = rs.credentials.fsuid ∧ md.group = creationGroup dir rs.credentials ∧
          after.fileSystem = k.fileSystem.createRegular parent name md k.freshFile) := by
  cases choice with
  | openedExisting _ _ _ _ _ target _ _ _ _ => exact (create_not_existing target).elim
  | created _ path copied parent name dir target inode fresh =>
    exact ⟨rfl,.inr ⟨path,parent,name,dir,inode,copied,target,fresh,_,rfl,rfl,rfl,rfl,rfl⟩⟩
  | failed err why =>
    cases why <;> try exact ⟨rfl,.inl rfl⟩
    case createdAfterLookup =>
      exact ⟨rfl,.inr ⟨_,_,_,_,_, by assumption, by assumption, by assumption,
        _,rfl,rfl,rfl,rfl,rfl⟩⟩
    case truncation =>
      exact (create_not_existing ‹Open.lookup _ _ createRequest _ = .existing _ _›).elim

/-- Creating /m can add an empty inode. It neither maps user memory nor adds
a backing page to any inode, including on an error after creation. -/
theorem create_choice_pages (k : KernelData) (rs : Open.Resources)
    (choice : Open.Choice k rs createRequest) :
    let after := (Open.effect k rs createRequest choice).kernel
    after.spaces = k.spaces ∧ ∀ p ∈ after.fileSystem.pages, p ∈ k.fileSystem.pages := by
  constructor
  · cases choice with
    | openedExisting _ _ _ _ _ target _ _ _ _ => exact (create_not_existing target).elim
    | created => rfl
    | failed _ why =>
      cases why <;> first | rfl | exact (create_not_existing ‹_›).elim
  · obtain ⟨_,unchanged | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,created⟩⟩ := create_choice_files k rs choice
    · rw [unchanged]; exact fun _ h => h
    · rw [created]
      intro p h
      obtain ⟨⟨id,content⟩,found,member⟩ := List.mem_flatMap.mp h
      have atFile := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found
      change (k.fileSystem.contents.insert k.freshFile (FileContents.known 0 {}))[id]? = some content at atFile
      rw [Std.TreeMap.getElem?_insert] at atFile
      split at atFile
      · cases atFile; contradiction
      · exact List.mem_flatMap.mpr ⟨(id,content),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr atFile,member⟩

private theorem install_file_no_kvm {k : KernelData} (old : LinuxUserProofs.VM.NoKvm k)
    (table fd id offset status cloexec) :
    LinuxUserProofs.VM.NoKvm (k.installOpenFile table fd ⟨.file id,offset,status⟩ cloexec) := by
  refine ⟨?_,old.vms⟩
  intro key file lookup object
  change (k.openFiles.openFiles.insert k.freshOpenFile
    (⟨.file id,offset,status⟩ : OpenFile))[key]? = some file at lookup
  rw [Std.TreeMap.getElem?_insert] at lookup
  split at lookup
  · cases lookup; intro equal; cases equal
  · exact old.files key file lookup object

theorem create_choice_no_kvm {k : KernelData} (old : LinuxUserProofs.VM.NoKvm k)
    (rs : Open.Resources) (choice : Open.Choice k rs createRequest) :
    LinuxUserProofs.VM.NoKvm (Open.effect k rs createRequest choice).kernel := by
  cases choice with
  | openedExisting _ _ _ _ _ target _ _ _ _ => exact (create_not_existing target).elim
  | created =>
    apply install_file_no_kvm
    exact ⟨old.files,old.vms⟩
  | failed _ why =>
    cases why <;> first | exact ⟨old.files,old.vms⟩ | exact (create_not_existing ‹_›).elim

theorem create_mode (parent : FileMetadata) (creds : Credentials) :
    creationMode parent creds 0o444 0o022 = 0o444 := by
  unfold creationMode
  dsimp only
  split <;> decide +kernel

theorem create_group {creds : Credentials} (gid : creds.fsgid = 0) :
    creationGroup {metadata .directory 0o755 with linkCount := 3} creds = 0 := gid

end ProvableZdr.Gate.Proof.Files
