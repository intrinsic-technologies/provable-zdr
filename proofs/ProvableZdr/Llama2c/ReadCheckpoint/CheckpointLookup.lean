import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFd
import ProvableZdr.Llama2c.Musl.Stdio.OpenChoice

namespace ProvableZdr.Llama2c.ReadCheckpoint
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files Spec Spec.Llama2c Composition Musl.Stdio

/-- Filesystem metadata used by the pathname walk and open implementation
    in addition to the bytes and mode bits recorded by v5 Files. -/
structure CheckpointOpenMetadata (l : Launch) : Prop where
  root : ∀ id rm, l.initial.external.fileSystem.root? = some id →
    l.initial.external.fileSystem.metadata.get? id = some rm →
    rm.encrypted = some false ∧ rm.hasAcl = false
  regular : ∀ m, l.initial.external.fileSystem.metadata.get? l.ports.model = some m →
    m.mountPoint = false ∧ m.hasAcl = false ∧ m.encrypted = some false ∧
    m.verity = some false ∧ m.dax = some false

/-- Frozen v5.2 records the resolver and regular-open facts for both reader opens. -/
theorem CheckpointOpenMetadata.atLaunch (l : Launch) : CheckpointOpenMetadata l := by
  constructor
  · intro id rm root lookup
    obtain ⟨rootId, _, rootMeta, _, _, found, _, _, _, _, stored, _, _, _, _, _, _,
      encrypted, _, _, acl, _⟩ := l.ok.files.root
    obtain rfl := Option.some.inj (root.symm.trans found)
    obtain rfl := Option.some.inj (lookup.symm.trans stored)
    exact ⟨encrypted, acl⟩
  · intro m lookup
    obtain ⟨fileMeta, _, stored, _, _, _, _, _, _, encrypted, verity, dax, acl, mount, _⟩ :=
      l.ok.files.regular _ _ (.inl ⟨rfl, rfl⟩)
    obtain rfl := Option.some.inj (lookup.symm.trans stored)
    exact ⟨mount, acl, encrypted, verity, dax⟩

/-- Both reader opens select the model inode under the explicit metadata
    used by the resolver. The root's mode is 0755. -/
theorem checkpointLookup {l : Launch} (features : CheckpointOpenMetadata l)
    (k : KernelData) (fs : k.fileSystem = l.initial.external.fileSystem)
    (mapped : k.hostFacts.fileIdentitiesMapped = .known true) (r : Open.Resources)
    (ptr createMode : BitVec 64) :
    ∃ m, k.fileSystem.metadata.get? l.ports.model = some m ∧
      Open.lookup k r (OpenLookup.readOnlyRequest ptr createMode) "/m".toUTF8.toList =
        .existing l.ports.model m := by
  obtain ⟨root,dir,rm,_,_,hr,hd,_,named,_,hm,kind,tyMode,_,_,ty,_⟩ := l.ok.files.root
  obtain ⟨m,_,fm,reg,tmpfs,mode,_⟩ := l.ok.files.regular _ _ (.inl ⟨rfl,rfl⟩)
  obtain ⟨enc, acl⟩ := features.root root rm hr hm
  obtain ⟨mount,noAcl,plain,verity,dax⟩ := features.regular m fm
  have walk := OpenLookup.resolveReleasePath hr hd hm kind ty (.inr tyMode) enc acl fm reg mount
    false named r.fsContext.currentDirectory r.credentials
  refine ⟨m, fs ▸ fm, ?_⟩
  exact OpenLookup.existingOfResolved r ptr false createMode mapped (fs ▸ fm) reg tmpfs mode
    noAcl plain verity dax (fs ▸ walk)

/-- Supply the existing open packet decoder with its pathname,
    inode, and read-only request. -/
theorem checkpointOpenFacts {l : Launch} (features : CheckpointOpenMetadata l)
    (k : KernelData) (fs : k.fileSystem = l.initial.external.fileSystem)
    (mapped : k.hostFacts.fileIdentitiesMapped = .known true) (r : Open.Resources)
    (ptr createMode : BitVec 64) (bytes : OpenLookup.PathWord r.space k.backing ptr false) :
    Nonempty (OpenLookup.Facts k r (OpenLookup.readOnlyRequest ptr createMode) l.ports.model) := by
  obtain ⟨md, found, look⟩ := checkpointLookup features k fs mapped r ptr createMode
  obtain ⟨fm,_,known,kind,_⟩ := l.ok.files.regular _ _ (.inl ⟨rfl,rfl⟩)
  rw [fs] at found
  have regular : md.kind = .regular := (Option.some.inj (found.symm.trans known)) ▸ kind
  refine ⟨⟨_, md, OpenLookup.prepared bytes createMode, look, ?_, rfl, ?_⟩⟩
  · simp only [Open.openTarget, regular]; split <;> rfl
  · intro d
    change (OpenLookup.readOnlyRequest 0).truncates d = false
    cases d <;> decide +kernel

end ProvableZdr.Llama2c.ReadCheckpoint
