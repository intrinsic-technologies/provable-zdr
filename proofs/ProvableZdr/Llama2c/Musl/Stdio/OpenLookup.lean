import ProvableZdr.Llama2c.Musl.Stdio.Launch
import LinuxUser.Syscalls.Files.Open

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenLookup
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files Spec Spec.Llama2c

private theorem permission {m : FileMetadata} (c : Credentials) (acl : m.hasAcl = false)
    (a : AccessRequest) (bits : ((m.mode = 0o555 ∨ m.mode = 0o755) ∧ a = { execute := true }) ∨
      (m.mode = 0o444 ∧ a = { read := true })) : checkPermission m c a = .permitted := by
  simp only [checkPermission, acl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  suffices permit : m.permissionBits c &&& a.bits = a.bits by simp [permittedByMode, permit]
  rcases bits with ⟨mode | mode, rfl⟩ | ⟨mode, rfl⟩ <;>
    simp only [FileMetadata.permissionBits, mode] <;> split <;> (first | rfl | split <;> rfl)

private theorem implementation {m : FileMetadata} (type : m.fileSystemType = some .tmpfs)
    (kind : m.kind = .regular) (enc : m.encrypted = some false)
    (verity : m.verity = some false) (dax : m.dax = some false) :
    checkedOpenImplementation m = .ok .shmem := by
  cases m
  dsimp only at *
  subst_vars
  rfl

/-- The two one-component release paths share this walk for every caller credential. -/
theorem resolveReleasePath {fs : FileSystem} {root f : FileId} {dir : Directory} {rm m : FileMetadata}
    (hr : fs.root? = some root) (hd : fs.directories.get? root = some dir)
    (hm : fs.metadata.get? root = some rm) (kind : rm.kind = .directory)
    (type : rm.fileSystemType = some .tmpfs) (mode : rm.mode = 0o555 ∨ rm.mode = 0o755)
    (encrypted : rm.encrypted = some false) (acl : rm.hasAcl = false)
    (fm : fs.metadata.get? f = some m) (regular : m.kind = .regular) (mount : m.mountPoint = false)
    (token : Bool) (entry : dir.entries.get? (if token then tokName else ckptName) = some (.known f))
    (start : FileId) (c : Credentials) :
    fs.resolveFrom start c (if token then "/t" else "/m").toUTF8.toList .follow = .found f m := by
  have perm : checkSearchPermission rm c = .permitted := permission c acl _ (.inl ⟨mode, rfl⟩)
  let bytes := (if token then "/t" else "/m").toUTF8.toList
  let name := if token then tokName else ckptName
  have good : bytes.isEmpty = false ∧ bytes.contains 0 = false ∧ bytes.length + 1 ≤ pathMax ∧
      (Path.parse bytes).absolute = true ∧ (Path.parse bytes).components = [name] ∧
      (Path.parse bytes).trailingSlash = false := by cases token <;> decide +kernel
  have ordinary : name ≠ Path.dot ∧ name ≠ Path.dotDot ∧ name.length ≤ nameMax := by
    cases token <;> decide +kernel
  change dir.entries.get? name = some (.known f) at entry
  change fs.resolveFrom start c bytes .follow = _
  simp only [FileSystem.resolveFrom, good.1, good.2.1, Nat.not_lt_of_ge good.2.2.1,
    good.2.2.2.1, good.2.2.2.2.1, good.2.2.2.2.2, Bool.false_eq_true, ↓reduceIte, hr]
  -- The pinned resolver keeps its recursive walk and directory check private.
  run_tac Lean.Elab.Tactic.unfoldTarget (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk)
  run_tac Lean.Elab.Tactic.unfoldTarget (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory)
  simp only [hd, hm, kind, type, FileSystemType.properties, encrypted, perm, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, ordinary.1, ordinary.2.1, Nat.not_lt_of_ge ordinary.2.2,
    List.isEmpty_nil, Bool.false_and, Bool.and_false,
    FinalComponentPolicy.checksProtectedRegular, entry, fm, mount, regular]

/-- The open dispatch after resolving the release pathname to its regular tmpfs inode. -/
theorem existingOfResolved {k : KernelData} (r : Open.Resources) (ptr : BitVec 64) (token : Bool)
    (createMode : BitVec 64) {f : FileId} {m : FileMetadata}
    (mapped : k.hostFacts.fileIdentitiesMapped = .known true)
    (fm : k.fileSystem.metadata.get? f = some m) (reg : m.kind = .regular)
    (tmpfs : m.fileSystemType = some .tmpfs) (mode : m.mode = 0o444)
    (noAcl : m.hasAcl = false) (plain : m.encrypted = some false)
    (verity : m.verity = some false) (dax : m.dax = some false)
    (walk : k.fileSystem.resolveFrom r.fsContext.currentDirectory r.credentials
      (if token then "/t" else "/m").toUTF8.toList .follow = .found f m) :
    Open.lookup k r (Open.Request.build At.AT_FDCWD ptr openFlagsRO createMode)
      (if token then "/t" else "/m").toUTF8.toList = .existing f m := by
  let path := (if token then "/t" else "/m").toUTF8.toList
  let req := Open.Request.build At.AT_FDCWD ptr openFlagsRO createMode
  change k.fileSystem.resolveFrom r.fsContext.currentDirectory r.credentials path .follow = .found f m at walk
  have policy : req.finalComponentPolicy = .follow := by
    change (Open.Request.build At.AT_FDCWD 0 openFlagsRO 0).finalComponentPolicy = .follow
    decide +kernel
  have flags : req.pathOnly = false ∧ req.directoryOnly = false ∧ req.creates = false ∧ req.modifies = false ∧
      req.accessRequest = { read := true } := by
    let q := Open.Request.build At.AT_FDCWD 0 openFlagsRO 0
    change q.pathOnly = false ∧ q.directoryOnly = false ∧ q.creates = false ∧ q.modifies = false ∧ q.accessRequest = _
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by cbv⟩
  have start : PathInit.lookupStart k r.fileTable r.fsContext req.dirfd path =
      .directory r.fsContext.currentDirectory := by simp [PathInit.lookupStart, req, Open.Request.build]
  have device : k.fileSystem.isDeviceNode f = false := by
    simp only [FileSystem.isDeviceNode, fm, Option.any_some, reg]; rfl
  have perm := permission r.credentials noAcl req.accessRequest (.inr ⟨mode, flags.2.2.2.2⟩)
  change Open.lookup k r req path = .existing f m
  have identities : k.hostFacts.fileIdentitiesMapped.requireHoldsExcept (.fileIdentities "open") = .ok () := by
    rw [mapped]; rfl
  rw [Open.lookup, start, identities, policy]
  simp only [Bool.false_eq_true, ↓reduceIte, walk, flags.1, flags.2.1,
    flags.2.2.1, flags.2.2.2.1, Bool.false_and, Bool.and_false, Bool.or_self, device,
    perm, implementation tmpfs reg plain verity dax, reg]

/-- In any kernel retaining the launch tree and identity mappings, each copied
release pathname identifies its regular inode for every set of open resources. -/
theorem existing {s : KernelState} {tid body ckpt tok} (files : FilesAre s tid body ckpt tok)
    (k : KernelData)
    (fs : k.fileSystem = s.external.fileSystem) (mapped : k.hostFacts.fileIdentitiesMapped = .known true)
    (r : Open.Resources) (ptr : BitVec 64) (token : Bool) (createMode : BitVec 64 := 0) :
    ∃ inode, k.fileSystem.metadata.get? (if token then tok else ckpt) = some inode ∧
      Open.lookup k r (Open.Request.build At.AT_FDCWD ptr openFlagsRO createMode)
        (if token then "/t" else "/m").toUTF8.toList =
        .existing (if token then tok else ckpt) inode := by
  let f := if token then tok else ckpt
  let path := (if token then "/t" else "/m").toUTF8.toList
  let req := Open.Request.build At.AT_FDCWD ptr openFlagsRO createMode
  have member : f ∈ [ckpt, tok] := by cases token <;> simp [f]
  obtain ⟨root, dir, rm, _, _, hr, hd, _, entries, hm, kind, type, _⟩ := files.root.root
  have named : dir.entries.get? (if token then tokName else ckptName) = some (.known f) := by
    apply Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp
    rw [entries]
    cases token <;> simp [f]
  have fi : FileIs s f (if token then tokBytes.toList else ckptBytes body) := by
    cases token
    · exact files.ckptFile
    · exact files.tokFile
  obtain ⟨m, _, fm, reg, tmpfs, _, mode, _⟩ := fi
  obtain ⟨rootMode, enc, acl⟩ := files.rootSearch root rm hr hm
  obtain ⟨plain, verity, dax, noAcl, mount⟩ := files.regularOpen f member m fm
  have walk := resolveReleasePath hr hd hm kind type (.inl rootMode) enc acl fm reg mount token named r.fsContext.currentDirectory r.credentials
  change s.external.fileSystem.resolveFrom r.fsContext.currentDirectory r.credentials path .follow = .found f m at walk
  exact ⟨m, fs ▸ fm, existingOfResolved r ptr token createMode mapped (fs ▸ fm) reg tmpfs
    mode noAcl plain verity dax (fs ▸ walk)⟩

/-- Loader acceptance already entails the separate identity-mapping guard in Open.lookup. -/
theorem mappedAtLaunch {elf s tid l input body sys user tty ckpt tok}
    (h : L2LaunchFor elf s tid l input body sys user tty ckpt tok) :
    s.external.hostFacts.fileIdentitiesMapped = .known true := by
  obtain ⟨prog, choice, _, _, loaded⟩ := h.loaded
  -- Whatever interpreter the loader opens, the launch passed its checks.
  obtain ⟨interpreter, ok⟩ := LinuxUserProofs.VM.failure_of_load loaded
  obtain ⟨_, rfl⟩ := LinuxUserProofs.VM.load_eq_build prog input l choice tid loaded
  change Recorded.known l.inherited.fileIdentitiesMapped = .known true
  have early : (Loader.layout prog input l choice).launchFailure prog input l = none := by
    unfold Loader.failure Loader.Layout.failure at ok
    cases e : (Loader.layout prog input l choice).launchFailure prog input l with
    | none => rfl
    | some r => rw [e] at ok; cases ok
  unfold Loader.Layout.launchFailure at early
  simp only [List.findSome?_eq_none_iff, List.mem_cons, List.mem_nil_iff, or_false,
    id_eq, forall_eq_or_imp, forall_eq] at early
  have inherited := early.2.2.1
  unfold Loader.inheritedFailure at inherited
  simp only [List.findSome?_eq_none_iff, List.mem_cons, List.mem_nil_iff, or_false,
    id_eq, forall_eq_or_imp, forall_eq] at inherited
  cases eq : l.inherited.fileIdentitiesMapped
  · simp [eq, Loader.failsIf] at inherited
  · rfl

theorem atLaunch {elf s tid l input body sys user tty ckpt tok}
    (h : L2LaunchFor elf s tid l input body sys user tty ckpt tok)
    (r : Open.Resources) (ptr : BitVec 64) (token : Bool) :
    ∃ inode, s.external.fileSystem.metadata.get? (if token then tok else ckpt) = some inode ∧
      Open.lookup s.external r (Open.Request.build At.AT_FDCWD ptr openFlagsRO 0)
        (if token then "/t" else "/m").toUTF8.toList = .existing (if token then tok else ckpt) inode :=
  existing h.files s.external rfl (mappedAtLaunch h) r ptr token

end ProvableZdr.Llama2c.Musl.Stdio.OpenLookup
