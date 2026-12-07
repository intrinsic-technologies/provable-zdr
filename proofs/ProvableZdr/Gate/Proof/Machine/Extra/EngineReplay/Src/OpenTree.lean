import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenLookupSite

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- The two literal paths in the engine's open policy. -/
inductive EngineOpenName where
  | model | tokenizer

def EngineOpenName.bytes : EngineOpenName → List UInt8
  | .model => [47,109]
  | .tokenizer => [47,116]

def EngineOpenName.entry : EngineOpenName → List UInt8
  | .model => Llama2c.ckptName
  | .tokenizer => Llama2c.tokName

def EngineOpenName.file : EngineOpenName → FileId
  | .model => soloPorts.model
  | .tokenizer => soloPorts.tokenizer

/-- Filesystem observations for either literal. They read no resource IDs of the calling task. -/
structure OpenTreeAt (fs : FileSystem) (n : EngineOpenName) where
  root : FileId
  dir : Directory
  rootMd : FileMetadata
  inode : FileMetadata
  rootAt : fs.root? = some root
  dirAt : fs.directories.get? root = some dir
  metadataAt : fs.metadata.get? root = some rootMd
  rootKind : rootMd.kind = .directory
  rootMode : rootMd.mode = 0o755
  rootFs : rootMd.fileSystemType = some .tmpfs
  rootEncrypted : rootMd.encrypted = some false
  rootAcl : rootMd.hasAcl = false
  link : dir.entries.get? n.entry = some (.known n.file)
  found : fs.metadata.get? n.file = some inode
  regular : inode.kind = .regular
  tmpfs : inode.fileSystemType = some .tmpfs
  mode : inode.mode = 0o444
  encrypted : inode.encrypted = some false
  verity : inode.verity = some false
  dax : inode.dax = some false
  acl : inode.hasAcl = false
  mount : inode.mountPoint = false

theorem treeOfLaunchFiles {s : KernelState} {tid body}
    (files : Llama2c.Files s tid body soloPorts.model soloPorts.tokenizer) (n : EngineOpenName) :
    Nonempty (OpenTreeAt s.external.fileSystem n) := by
  obtain ⟨r,d,md,_,_,root,dir,_,model,tok,rootAt,kind,mode,_,_,fs,_,enc,_,_,acl,_⟩ := files.root
  have picked : ∃ bytes, (n.file = soloPorts.model ∧ bytes = Llama2c.ckptBytes body) ∨
      (n.file = soloPorts.tokenizer ∧ bytes = Llama2c.tokBytes.toList) := by
    cases n
    · exact ⟨_,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨_,which⟩ := picked
  obtain ⟨inode,_,found,reg,tmp,perm,_,_,_,en,ve,dx,ac,mt,_⟩ := files.regular _ _ which
  exact ⟨⟨r,d,md,inode,root,dir,rootAt,kind,mode,fs,enc,acl,by cases n <;> assumption,
    found,reg,tmp,perm,en,ve,dx,ac,mt⟩⟩

theorem soloOpenTree {b req weights run loaded past s}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) (n : EngineOpenName) :
    Nonempty (OpenTreeAt s.external.fileSystem n) := by
  have fs := (ProvableZdr.Gate.LinuxLemmas.prefix_state (safe _ _ _ _ _ _ _ _ launch.2.1) (past.map Edge.decision)).files.1
  have cut := (extend_solo_prefix hist live []).1
  simp only [Ladder.trace,List.append_nil] at cut
  rw [cut] at fs
  rw [fs]
  exact treeOfLaunchFiles launch.2.1.files n

local macro "searchEngineDir" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory))

private theorem rootSearch {fs n} (h : OpenTreeAt fs n) (c : Credentials) :
    searchEngineDir fs c h.root = .ok (h.dir,h.rootMd) := by
  have permission : checkSearchPermission h.rootMd c = .permitted := by
    by_cases owner : c.fsuid = h.rootMd.owner
    · simp [checkSearchPermission,checkPermission,permittedByMode,FileMetadata.permissionBits,
        owner,h.rootMode,h.rootAcl,AccessRequest.bits]
    · by_cases group : c.fsgid = h.rootMd.group ∨ h.rootMd.group ∈ c.supplementaryGroups <;>
        simp [checkSearchPermission,checkPermission,permittedByMode,FileMetadata.permissionBits,
          owner,group,h.rootMode,h.rootAcl,AccessRequest.bits]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory))))
  simp only [h.dirAt,h.metadataAt,h.rootKind,h.rootFs,h.rootEncrypted,
    show FileSystemType.tmpfs.properties.resolvesNames = true by decide +kernel,
    Bool.not_true,Bool.false_eq_true,ite_false,permission]

theorem openTreeResolve {fs n} (h : OpenTreeAt fs n) (cwd : FileId) (cred : Credentials) :
    fs.resolveFrom cwd cred n.bytes .follow = .found n.file h.inode := by
  have facts : n.bytes.isEmpty = false ∧ n.bytes.contains (0 : UInt8) = false ∧
      ¬ n.bytes.length + 1 > pathMax ∧ Path.parse n.bytes = ⟨true,[n.entry],false⟩ ∧
      n.entry ≠ Path.dot ∧ n.entry ≠ Path.dotDot ∧ ¬ n.entry.length > nameMax := by
    cases n <;> exact ⟨rfl,rfl,by decide +kernel,by rfl',by decide +kernel,by decide +kernel,by decide +kernel⟩
  obtain ⟨nonempty,noNul,short,parsed,plain,dotDot,length⟩ := facts
  simp only [FileSystem.resolveFrom,nonempty,noNul,short,parsed,h.rootAt,
    Bool.false_eq_true,↓reduceIte]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk))))
  simp only [rootSearch h,plain,dotDot,length,h.link,h.found,h.mount,h.regular,↓reduceIte,List.isEmpty_nil,
    Bool.true_and,Bool.false_and,Bool.false_eq_true,bind,pure]
  rfl

private theorem treeImpl {fs n} (h : OpenTreeAt fs n) : checkedOpenImplementation h.inode = .ok .shmem := by
  unfold checkedOpenImplementation
  rw [h.tmpfs,h.regular]
  change (match (privconst% LinuxUser.Syscalls.Files.Descriptor LinuxUser.Syscalls.Files.featureFactsGap?)
    "open" h.inode with | some reason => Except.error reason | none => .ok FileSystemImplementation.shmem) = _
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Descriptor `LinuxUser.Syscalls.Files.featureFactsGap?))))
  rw [h.encrypted,h.verity,h.dax]
  rfl

theorem openTreeLookup {k : KernelData} (r : Open.Resources) {n}
    (h : OpenTreeAt k.fileSystem n) (p mode : BitVec 64)
    (identity : k.hostFacts.fileIdentitiesMapped = .known true) :
    Open.lookup k r (openRequest p mode) n.bytes = .existing n.file h.inode := by
  let q := openRequest p mode
  have permission : checkPermission h.inode r.credentials q.accessRequest = .permitted := by
    have access : q.accessRequest = {read := true} := by change (openRequest 0 0).accessRequest = _; rfl'
    by_cases owner : r.credentials.fsuid = h.inode.owner
    · simp [checkPermission,permittedByMode,FileMetadata.permissionBits,owner,h.mode,h.acl,access,AccessRequest.bits]
    · by_cases group : r.credentials.fsgid = h.inode.group ∨ h.inode.group ∈ r.credentials.supplementaryGroups <;>
        simp [checkPermission,permittedByMode,FileMetadata.permissionBits,owner,group,h.mode,h.acl,access,AccessRequest.bits]
  have flags : q.finalComponentPolicy = .follow ∧ q.pathOnly = false ∧ q.directoryOnly = false ∧ q.creates = false := by
    change (openRequest 0 0).finalComponentPolicy = .follow ∧ (openRequest 0 0).pathOnly = false ∧
      (openRequest 0 0).directoryOnly = false ∧ (openRequest 0 0).creates = false
    decide +kernel
  have start : PathInit.lookupStart k r.fileTable r.fsContext q.dirfd n.bytes = .directory r.fsContext.currentDirectory := by
    simp [PathInit.lookupStart,q,Open.Request.build]
  have node : k.fileSystem.isDeviceNode n.file = false := by rw [FileSystem.isDeviceNode,h.found]; simp [h.regular,FileKind.specialDevice?]
  have modifies : q.modifies = false := openReadOnly p mode
  change Open.lookup k r q n.bytes = _
  simp only [Open.lookup,start,identity,show (Recorded.known true).requireHoldsExcept (.fileIdentities "open") = .ok () from rfl,
    flags.1,openTreeResolve h,flags.2.1,flags.2.2.1,flags.2.2.2,h.regular,node,modifies,show (FileKind.regular == FileKind.socket) = false from rfl,
    permission,treeImpl h,Bool.false_and,Bool.and_false,Bool.false_or,Bool.false_eq_true,↓reduceIte]

/-- Build the complete pathname/lookup/target certificate from the actual tree rows and
the pathname bytes the VFS already copied. -/
theorem lookupOfTree {k : KernelData} {r : Open.Resources} {p mode : BitVec 64} {n}
    (h : OpenTreeAt k.fileSystem n) (identity : k.hostFacts.fileIdentitiesMapped = .known true)
    (prepared : Open.prepare k r (openRequest p mode) = .ready n.bytes) :
    ∃ c : OpenLookupAt k r (openRequest p mode) n.file, c.path = n.bytes ∧ c.inode = h.inode := by
  exact ⟨⟨n.bytes,h.inode,prepared,openTreeLookup r h p mode identity,openTargetRegular _ _ _ _ h.regular,
    openRequest_flags ..,by intro device; change (openRequest 0 0).truncates device = false; cases device <;> decide +kernel⟩,rfl,rfl⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
