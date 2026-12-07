import ProvableZdr.Gate.Proof.Files.MetadataSyscalls
import ProvableZdr.Gate.Proof.Files.ReleaseReferences
import ProvableZdr.Gate.Proof.Files.UserCopy
import ProvableZdr.Gate.Proof.Files.ReleaseTables
import ProvableZdr.Gate.Proof.Files.CloseReferences
import ProvableZdr.Gate.Proof.Files.StackReferences

/-! # `RefKept`: the file cursor and the reference bound across kernel operations

`RefKept k u` says an operation from `k` to `u` keeps `fileSystem.nextFile` and keeps every file
reference the allocator scans (`BoundedReferences`, with `OnlyVsockSockets`) below the source
cursor. The `RefWalk` files (`RefCore`, `RefRelease`, `RefEngine`, `RefResume`, `RefSyscalls`)
are translations of the `MetaWalk` files (`MetadataCore` … `MetadataSyscalls`) with `MetaKept`
replaced by `RefKept`; they keep the `MetaWalk` combinator and lemma names.
-/

namespace ProvableZdr.Gate.Proof.Files.Ref
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

local macro "kindBound" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.BootReferences `ProvableZdr.Gate.Proof.Files.kindBound))

/-- The reference bound at `n`, with the vsock-only socket table that makes the socket
projection vacuous. -/
abbrev Kept (n : Nat) (k : KernelData) : Prop := BoundedReferences n k ∧ OnlyVsockSockets k

/-- From a source that has the reference bound at its cursor (and only vsock sockets), the
cursor is unchanged and the bound at it is kept. -/
structure RefKept (k u : KernelData) : Prop where
  step : Kept k.fileSystem.nextFile k →
    u.fileSystem.nextFile = k.fileSystem.nextFile ∧ Kept k.fileSystem.nextFile u

theorem RefKept.of_both {k u : KernelData} (cursor : u.fileSystem.nextFile = k.fileSystem.nextFile)
    (refs : Kept k.fileSystem.nextFile k → Kept k.fileSystem.nextFile u) : RefKept k u :=
  ⟨fun old => ⟨cursor, refs old⟩⟩

theorem RefKept.refl (k : KernelData) : RefKept k k := ⟨fun old => ⟨rfl, old⟩⟩

theorem RefKept.trans {a b c : KernelData} (ab : RefKept a b) (bc : RefKept b c) : RefKept a c := by
  refine ⟨fun old => ?_⟩
  obtain ⟨cur1, mid⟩ := ab.step old
  rw [← cur1] at mid
  obtain ⟨cur2, last⟩ := bc.step mid
  rw [cur1] at last
  exact ⟨cur2.trans cur1, last⟩

/-- On main every socket is AF_VSOCK: `Socket.ProtocolState` has the one constructor. -/
theorem onlyVsock (k : KernelData) : OnlyVsockSockets k := by
  intro _ sock _
  cases h : sock.protocolState with
  | vsock st => exact ⟨st, h⟩

theorem vsock_of_sockets {k u : KernelData} (same : u.sockets = k.sockets)
    (old : OnlyVsockSockets k) : OnlyVsockSockets u := by
  intro id sock found
  apply old id sock
  simpa only [KernelData.socket?, same] using found

/-- A user copy, a task row update or anything else that keeps the filesystem and the
socket table and the reference bound at every `n`. -/
theorem RefKept.of_copy {k u : KernelData} (copy : CopyFrame k u) : RefKept k u :=
  RefKept.of_both (congrArg FileSystem.nextFile copy.filesystem)
    (fun old => ⟨copy.refs old.1, vsock_of_sockets copy.sockets old.2⟩)

/-- An update that keeps the filesystem, the description rows, the address spaces, the fs
contexts and the pending execs. -/
theorem RefKept.of_fields {k u : KernelData}
    (fs : u.fileSystem = k.fileSystem := by rfl)
    (open_ : u.openFiles.openFiles = k.openFiles.openFiles := by rfl)
    (spaces : u.spaces = k.spaces := by rfl)
    (contexts : u.fsContexts = k.fsContexts := by rfl)
    (execs : u.pendingExecs = k.pendingExecs := by rfl) : RefKept k u := by
  refine RefKept.of_both (congrArg FileSystem.nextFile fs) (fun ⟨old, _⟩ => ⟨?_, onlyVsock u⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fs]; exact old.tree
  · rw [contexts]; exact old.cwd
  · rw [open_]; exact old.opened
  · rw [spaces]; exact old.spaces
  · rw [execs]; exact old.execs

/-- A socket-table update that keeps every socket a vsock socket. -/
theorem RefKept.of_vsock {k u : KernelData}
    (vs : OnlyVsockSockets k → OnlyVsockSockets u)
    (fs : u.fileSystem = k.fileSystem := by rfl)
    (open_ : u.openFiles.openFiles = k.openFiles.openFiles := by rfl)
    (spaces : u.spaces = k.spaces := by rfl)
    (contexts : u.fsContexts = k.fsContexts := by rfl)
    (execs : u.pendingExecs = k.pendingExecs := by rfl) : RefKept k u := by
  refine RefKept.of_both (congrArg FileSystem.nextFile fs) (fun ⟨old, v⟩ => ⟨?_, vs v⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fs]; exact old.tree
  · rw [contexts]; exact old.cwd
  · rw [open_]; exact old.opened
  · rw [spaces]; exact old.spaces
  · rw [execs]; exact old.execs

local macro "modifyProtocols" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.NetworkPeer `ProvableZdr.Gate.Proof.modify_protocols))

theorem RefKept.modifySocket (k : KernelData) (id : SocketId) (f : Socket → Socket)
    (keep : ∀ sock, VsockProtocol sock → VsockProtocol (f sock)) :
    RefKept k (k.modifySocket id f) :=
  RefKept.of_vsock (fun vs => modifyProtocols vs id f keep)

theorem RefKept.grow (k : KernelData) (id start count perm kind)
    (small : ∀ n, BoundedReferences n k → kindBound n kind) :
    RefKept k (StackGrowth.grow k id start count perm kind) := by
  have tree : (StackGrowth.grow k id start count perm kind).fileSystem = k.fileSystem := by
    unfold StackGrowth.grow; split <;> rfl
  have sockets : (StackGrowth.grow k id start count perm kind).sockets = k.sockets := by
    unfold StackGrowth.grow; split <;> rfl
  exact RefKept.of_both (congrArg FileSystem.nextFile tree)
    (fun old => ⟨grow_references old.1 (small _ old.1), vsock_of_sockets sockets old.2⟩)

theorem RefKept.copyToUser {k next : KernelData} {addr bytes}
    (ok : k.copyToUser addr bytes = some next) : RefKept k next :=
  RefKept.of_copy (copy_frame ok)

theorem RefKept.failedStore (k : KernelData) (addr n : Nat) : RefKept k (k.failedStore addr n) :=
  RefKept.of_copy (failed_store_frame k addr n)

theorem RefKept.cow_pages (k : KernelData) (sid : AddressSpaceId) (address count : Nat) :
    RefKept k (k.copyFilePages sid address count) :=
  RefKept.of_copy (Files.cow_pages k sid address count)

theorem RefKept.cow_page (k : KernelData) (sid : AddressSpaceId) (page : Nat) :
    RefKept k ((k.copyFilePage sid page).getD k) :=
  RefKept.of_copy (Files.cow_page k sid page)

/-- Replacing the contents of a file that already has contents keeps the tree bound. -/
theorem tree_contents_insert {n : Nat} {fs : FileSystem} (old : BoundedTree n fs) {file : FileId}
    (present : file ∈ fs.contents) (c : FileContents) :
    BoundedTree n { fs with contents := fs.contents.insert file c } := by
  refine ⟨fun key mem => ?_, old.metaKeys, old.dirs⟩
  have mem' : key ∈ fs.contents.insert file c := Std.TreeMap.mem_keys.mp mem
  rcases Std.TreeMap.mem_insert.mp mem' with eq | was
  · have : file = key := Std.LawfulEqCmp.eq_of_compare eq
    subst this
    exact old.contents _ (Std.TreeMap.mem_keys.mpr present)
  · exact old.contents _ (Std.TreeMap.mem_keys.mpr was)

/-- A map over the address spaces that keeps each space's executable, interpreter and regions. -/
theorem spaces_map {n : Nat} {k : KernelData}
    (old : ∀ p ∈ k.spaces.toList, (∀ id, p.2.executable = some id → id < n) ∧
      (∀ id, p.2.interpreter = some id → id < n) ∧
      ∀ r ∈ p.2.regions.toList,
        (match r.2.kind with | .privateFile f | .sharedFile f _ => f.file < n | _ => True))
    (f : AddressSpaceId → AddressSpace → AddressSpace)
    (exe : ∀ id sp, (f id sp).executable = sp.executable)
    (regions : ∀ id sp, (f id sp).regions = sp.regions)
    (interp : ∀ id sp, (f id sp).interpreter = sp.interpreter) :
    ∀ p ∈ (k.spaces.map f).toList, (∀ id, p.2.executable = some id → id < n) ∧
      (∀ id, p.2.interpreter = some id → id < n) ∧
      ∀ r ∈ p.2.regions.toList,
        (match r.2.kind with | .privateFile f | .sharedFile f _ => f.file < n | _ => True) := by
  rintro ⟨sid, sp⟩ mem
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.getElem?_map] at mem
  obtain ⟨orig, was, rfl⟩ := Option.map_eq_some_iff.mp mem
  have := old (sid, orig) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was)
  dsimp only at this ⊢
  rw [exe, regions, interp]
  exact this

theorem present_of_get {k : KernelData} {file : FileId} {c : FileContents}
    (found : k.fileSystem.contents.get? file = some c) : file ∈ k.fileSystem.contents :=
  Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [← Std.TreeMap.get?_eq_getElem?, found]; rfl)

/-- Replacing an existing file's contents (and the backing store) keeps the cursor and bound. -/
theorem RefKept.setContents (k : KernelData) {file : FileId} {c0 : FileContents}
    (found : k.fileSystem.contents.get? file = some c0) (c : FileContents) (b : BackingStore) :
    RefKept k { k with backing := b, fileSystem := k.fileSystem.setContents file c } :=
  RefKept.of_both rfl (fun ⟨old, vs⟩ => ⟨⟨tree_contents_insert old.tree (present_of_get found) c, old.cwd,
    old.opened, old.spaces, old.execs⟩, vsock_of_sockets rfl vs⟩)

theorem RefKept.setContents' (k : KernelData) {file : FileId} {c0 : FileContents}
    (found : k.fileSystem.contents.get? file = some c0) (c : FileContents) :
    RefKept k { k with fileSystem := k.fileSystem.setContents file c } :=
  RefKept.setContents k found c k.backing

/-- A map over the pages of the address spaces. -/
theorem RefKept.spacesMap (s : KernelData) (f : AddressSpaceId → AddressSpace → AddressSpace)
    (exe : ∀ id sp, (f id sp).executable = sp.executable)
    (regions : ∀ id sp, (f id sp).regions = sp.regions)
    (interp : ∀ id sp, (f id sp).interpreter = sp.interpreter := by intros; rfl) :
    RefKept s { s with spaces := s.spaces.map f } :=
  RefKept.of_both rfl (fun ⟨old, vs⟩ => ⟨⟨old.tree, old.cwd, old.opened,
    spaces_map old.spaces f exe regions interp, old.execs⟩, vsock_of_sockets rfl vs⟩)

local macro "descriptionsMapEpolls" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.ReleaseReferences `ProvableZdr.Gate.Proof.Files.map_epolls))

/-- Rewriting the epoll instances keeps every description's file target. -/
theorem RefKept.mapEpolls (k : KernelData) (f : Epoll.State → Epoll.State) :
    RefKept k { k with openFiles := k.openFiles.mapEpolls f } :=
  RefKept.of_both rfl (fun ⟨old, vs⟩ => ⟨⟨old.tree, old.cwd, descriptionsMapEpolls old.opened f,
    old.spaces, old.execs⟩, vsock_of_sockets rfl vs⟩)

local macro "releaseSocketRefs" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.CloseReferences `ProvableZdr.Gate.Proof.Files.release_socket_references))
local macro "resourceTables" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.ReleaseTables `ProvableZdr.Gate.Proof.Files.resource_tables))
local macro "irqfdRefs" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.ReleaseReferences `ProvableZdr.Gate.Proof.Files.irqfds))
local macro "irqView" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.Dispatch `ProvableZdr.Gate.Proof.Files.irq))

/-- Erasing a socket row (the last close of a vsock description). -/
theorem RefKept.eraseSocket (k : KernelData) (id : SocketId) :
    RefKept k { k with sockets.sockets := k.sockets.sockets.erase id } :=
  RefKept.of_both rfl (fun ⟨old, _⟩ => ⟨releaseSocketRefs old id, onlyVsock _⟩)

theorem RefKept.releaseFileResourcesDirect (k : KernelData) (file : OpenFileId) :
    RefKept k (LinuxUserProofs.VM.releasedFileResources k file) :=
  RefKept.of_both (congrArg (fun v => v.1.nextFile) (resourceTables k file))
    (fun old => ⟨release_resource_references old.1 file,
      vsock_of_sockets (release_resource_sockets k file) old.2⟩)

private theorem fsCmp (a b : FsContextId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdFsContextId.ord]

scoped instance fsContextTransCmp : Std.TransCmp (compare : FsContextId → FsContextId → Ordering) where
  eq_swap := by intros; simp only [fsCmp]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by intros; simp only [fsCmp] at *; exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

scoped instance fsContextLawfulEqCmp : Std.LawfulEqCmp (compare : FsContextId → FsContextId → Ordering) := ⟨by
  intro a b eq
  rw [fsCmp] at eq
  exact congrArg FsContextId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)⟩

theorem eraseSubset {α β : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.TreeMap α β cmp) (key : α) : (m.erase key).toList ⊆ m.toList := by
  rintro ⟨i, v⟩ mem
  have hit := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  rw [Std.TreeMap.getElem?_erase] at hit
  split at hit
  · contradiction
  · exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit

theorem filterSubset {α β : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.TreeMap α β cmp) (f : α → β → Bool) : (m.filter f).toList ⊆ m.toList := by
  rintro ⟨i, v⟩ mem
  have hit := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  rw [Std.TreeMap.getElem?_filter] at hit
  refine Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_
  cases hm : m[i]? with
  | none => simp [hm] at hit
  | some w =>
    simp only [hm] at hit
    unfold Option.pfilter at hit
    split at hit <;> simp_all

/-- A step that may erase one address space and one fs context (the exit release of a task's
last references); every other scanned table is unchanged. -/
theorem RefKept.of_erase {k u : KernelData}
    (spaces : u.spaces = k.spaces ∨ ∃ sid, u.spaces = k.spaces.erase sid := by
      first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩)
    (contexts : u.fsContexts = k.fsContexts ∨ ∃ cid, u.fsContexts = k.fsContexts.erase cid := by
      first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩)
    (fs : u.fileSystem = k.fileSystem := by rfl)
    (open_ : u.openFiles.openFiles = k.openFiles.openFiles := by rfl)
    (execs : ∀ p ∈ u.pendingExecs.toList, p ∈ k.pendingExecs.toList := by
      first | exact fun _ h => h | exact eraseSubset _ _ | exact filterSubset _ _) : RefKept k u := by
  refine RefKept.of_both (congrArg FileSystem.nextFile fs)
    (fun ⟨old, _⟩ => ⟨?_, onlyVsock u⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fs]; exact old.tree
  · rcases contexts with eq | ⟨cid, eq⟩ <;> rw [eq]
    · exact old.cwd
    · exact fun p hp => old.cwd p (eraseSubset _ _ hp)
  · rw [open_]; exact old.opened
  · rcases spaces with eq | ⟨sid, eq⟩ <;> rw [eq]
    · exact old.spaces
    · exact fun p hp => old.spaces p (eraseSubset _ _ hp)
  · exact fun p hp => old.execs p (execs p hp)

local macro "modSpaceRefs" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.StackReferences `ProvableZdr.Gate.Proof.Files.modSpace))
local macro "unmappedSpace" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.StackReferences `ProvableZdr.Gate.Proof.Files.unmapped))

/-- An address space whose executable, interpreter and file-backed regions are below `n`. -/
def SpaceBelow (n : Nat) (sp : AddressSpace) : Prop :=
  (∀ i, sp.executable = some i → i < n) ∧ (∀ i, sp.interpreter = some i → i < n) ∧
    Files.regionsBelow n sp

theorem RefKept.modifySpaceKeep (k : KernelData) (sid : AddressSpaceId) (f : AddressSpace → AddressSpace)
    (keep : ∀ n sp, SpaceBelow n sp → SpaceBelow n (f sp)) : RefKept k (k.modifySpace sid f) :=
  ⟨fun old => ⟨rfl, modSpaceRefs old.1 sid f (keep _), vsock_of_sockets rfl old.2⟩⟩

theorem RefKept.unmapPages (k : KernelData) (sid : AddressSpaceId) (start count : Nat) :
    RefKept k (k.unmapPages sid start count) :=
  RefKept.modifySpaceKeep k sid _ (fun _ _ h => unmappedSpace h start count)

/-- Installing an open file description whose target is below every bound the source has
(any non-file, non-driver target, or a target already present). -/
theorem RefKept.openInsert (k : KernelData) (id : OpenFileId) (f : OpenFile)
    (admissible : ∀ n, BoundedReferences n k → match f.target with
      | .file i => i < n | .driver d => ∀ i, d.node? = some i → i < n | _ => True := by
      intros; trivial) :
    RefKept k { k with openFiles := k.openFiles.insert id f } := by
  refine ⟨fun ⟨old, vs⟩ => ⟨rfl, ⟨old.tree, old.cwd, ?_, old.spaces, old.execs⟩,
    vsock_of_sockets rfl vs⟩⟩
  rintro ⟨fd, g⟩ mem
  have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  change (k.openFiles.openFiles.insert id f)[fd]? = some g at found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found; exact admissible _ old
  · exact old.opened (fd, g) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)

/-- Replacing a present description by one with the same target. -/
theorem RefKept.openReplace (k : KernelData) (id : OpenFileId) (g f : OpenFile)
    (present : k.openFiles.openFiles.get? id = some g) (same : f.target = g.target) :
    RefKept k { k with openFiles := k.openFiles.insert id f } :=
  RefKept.openInsert k id f (fun _ old => by
    rw [same]
    exact old.opened (id, g) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
      (by simpa only [Std.TreeMap.get?_eq_getElem?] using present)))

/-- Any step from a kernel that is not vsock-only (unreachable from a `Kept` source). -/
theorem RefKept.vacuous {k u : KernelData} (no : OnlyVsockSockets k → False) : RefKept k u :=
  ⟨fun old => (no old.2).elim⟩

/-- Close a `RefKept` goal whose branch found a non-vsock socket in the source. -/
macro "ref_vacuous" : tactic => `(tactic| exact RefKept.vacuous (fun vs => by
  obtain ⟨_, hs⟩ := vs _ _ (by assumption); cases hs))

/-- Modifying one open file description, keeping its target below every bound. -/
theorem RefKept.openModify (k : KernelData) (id : OpenFileId) (g : OpenFile → OpenFile)
    (keep : ∀ n (o : OpenFile), (match o.target with
        | .file i => i < n | .driver d => ∀ i, d.node? = some i → i < n | _ => True) →
      (match (g o).target with
        | .file i => i < n | .driver d => ∀ i, d.node? = some i → i < n | _ => True) := by
      intros; trivial) :
    RefKept k { k with openFiles := { k.openFiles with openFiles := k.openFiles.openFiles.modify id g } } := by
  refine ⟨fun ⟨old, vs⟩ => ⟨rfl, ⟨old.tree, old.cwd, ?_, old.spaces, old.execs⟩,
    vsock_of_sockets rfl vs⟩⟩
  rintro ⟨fd, o⟩ mem
  have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  change (k.openFiles.openFiles.modify id g)[fd]? = some o at found
  rw [Std.TreeMap.getElem?_modify] at found
  split at found
  · cases was : k.openFiles.openFiles[id]? with
    | none => rw [was] at found; contradiction
    | some before =>
      rw [was] at found
      cases found
      rename_i cmp
      have same : id = fd := Std.LawfulEqCmp.eq_of_compare cmp
      subst same
      exact keep _ before (old.opened (id, before) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was))
  · exact old.opened (fd, o) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)

local macro "mappedSpace" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.StackReferences `ProvableZdr.Gate.Proof.Files.mapped))
local macro "advanceBound" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.BootReferences `ProvableZdr.Gate.Proof.Files.advanceBound))

/-- The bound on one description's target, as `BoundedReferences.opened` states it. -/
abbrev TargetBelow (n : Nat) (t : OpenTarget) : Prop :=
  match t with | .file i => i < n | .driver d => ∀ i, d.node? = some i → i < n | _ => True

theorem bounded_openInsert {n : Nat} {k : KernelData} (old : BoundedReferences n k) (id : OpenFileId)
    (f : OpenFile) (small : TargetBelow n f.target) :
    BoundedReferences n { k with openFiles := k.openFiles.insert id f } := by
  refine ⟨old.tree, old.cwd, ?_, old.spaces, old.execs⟩
  rintro ⟨fd, g⟩ mem
  have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  change (k.openFiles.openFiles.insert id f)[fd]? = some g at found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found; exact small
  · exact old.opened (fd, g) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)

/-- Moving the offset of a present description. -/
theorem RefKept.setOpenFileOffset (k : KernelData) (id : OpenFileId) (o : OpenFile) (offset : Nat)
    (present : k.openFiles.openFiles.get? id = some o) :
    RefKept k (k.setOpenFileOffset id o offset) :=
  RefKept.openReplace k id o _ present rfl

/-- Moving the offset of a description present at an earlier kernel `k0`, after a step `k0 → k`
that kept the bound. -/
theorem RefKept.setOpenFileOffsetFrom {k0 k : KernelData} {id : OpenFileId} {o : OpenFile}
    (present : k0.openFiles.openFiles.get? id = some o) (hk : RefKept k0 k) (offset : Nat) :
    RefKept k0 (k.setOpenFileOffset id o offset) := by
  refine ⟨fun old => ?_⟩
  obtain ⟨cursor, mid, vs⟩ := hk.step old
  refine ⟨cursor, bounded_openInsert mid id _ ?_, vsock_of_sockets rfl vs⟩
  exact old.1.opened (id, o) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
    (by simpa only [Std.TreeMap.get?_eq_getElem?] using present))

theorem spaceBelow_splitAt {n : Nat} {sp : AddressSpace} (old : SpaceBelow n sp) (page : Nat) :
    SpaceBelow n (sp.splitAt page) := by
  unfold AddressSpace.splitAt
  cases found : sp.region? page with
  | none => exact old
  | some e =>
    obtain ⟨first, region⟩ := e
    dsimp only
    split
    · exact old
    · refine ⟨old.1, old.2.1, ?_⟩
      have prior := old.2.2 (VM.region_mem_of_lookup found)
      intro i r eq
      change ((sp.regions.insert first _).insert page _)[i]? = some r at eq
      rw [Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_insert] at eq
      split at eq
      · cases eq; exact advanceBound prior _
      · split at eq
        · cases eq; exact advanceBound prior _
        · exact old.2.2 eq

theorem spaceBelow_splitRange {n : Nat} {sp : AddressSpace} (old : SpaceBelow n sp) (start count : Nat) :
    SpaceBelow n (sp.splitRange start count) := by
  unfold AddressSpace.splitRange
  split
  · exact old
  · exact spaceBelow_splitAt (spaceBelow_splitAt old _) _

private theorem spaceBelow_splitIte {n : Nat} {sp : AddressSpace} (old : SpaceBelow n sp) (c : Bool)
    (page : Nat) : SpaceBelow n (if c = true then sp.splitAt page else sp) := by
  split
  · exact spaceBelow_splitAt old _
  · exact old

private theorem spaceBelow_mapRegions {n : Nat} {sp : AddressSpace} (old : SpaceBelow n sp)
    (f : Nat → AddressSpace.Region → AddressSpace.Region) (kind : ∀ a r, (f a r).kind = r.kind) :
    SpaceBelow n { sp with regions := sp.regions.map f } := by
  refine ⟨old.1, old.2.1, ?_⟩
  intro i r eq
  change (sp.regions.map f)[i]? = some r at eq
  rw [Std.TreeMap.getElem?_map] at eq
  cases was : sp.regions[i]? with
  | none => rw [was] at eq; cases eq
  | some r0 =>
    rw [was] at eq
    cases eq
    show kindBound n (f i r0).kind
    rw [kind]
    exact old.2.2 was

/-- A region-property change that keeps every region's backing kind (`protectPages`,
`lockPages`). -/
theorem spaceBelow_modifyRegions {n : Nat} {sp : AddressSpace} (old : SpaceBelow n sp) (start count : Nat)
    (change : AddressSpace.Region → AddressSpace.Region) (kind : ∀ r, (change r).kind = r.kind) :
    SpaceBelow n (sp.modifyRegions start count change) := by
  unfold AddressSpace.modifyRegions
  dsimp only
  split
  · exact old
  · apply spaceBelow_mapRegions _ _ (fun _ r => by (try dsimp only); split <;> first | rfl | exact kind r)
    exact spaceBelow_splitIte (spaceBelow_splitIte old _ _) _ _

theorem RefKept.splitRange (k : KernelData) (sid : AddressSpaceId) (start count : Nat) :
    RefKept k (k.modifySpace sid fun x => x.splitRange start count) :=
  RefKept.modifySpaceKeep k sid _ (fun _ _ h => spaceBelow_splitRange h start count)

theorem RefKept.protectPages (k : KernelData) (sid : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) :
    RefKept k (k.modifySpace sid fun x => x.protectPages start count perm) :=
  RefKept.modifySpaceKeep k sid _ (fun _ _ h => spaceBelow_modifyRegions h start count _ (fun _ => rfl))

/-- Installing a region whose backing kind is below every bound the source has. -/
theorem RefKept.mapRegion (k : KernelData) (sid : AddressSpaceId) (start : Nat)
    (region : AddressSpace.Region) (pageAt : Nat → AddressSpace.Page)
    (small : ∀ n, BoundedReferences n k → kindBound n region.kind) :
    RefKept k (k.modifySpace sid fun sp => sp.mapRegion start region pageAt) :=
  ⟨fun old => ⟨rfl, modSpaceRefs old.1 sid _ (fun _ h => mappedSpace h start region pageAt (small _ old.1)),
    vsock_of_sockets rfl old.2⟩⟩

theorem RefKept.mapFreshPages (k : KernelData) (sid : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (down : Bool)
    (small : ∀ n, BoundedReferences n k → kindBound n kind) :
    RefKept k (k.mapFreshPages sid start count perm kind down) := by
  unfold KernelData.mapFreshPages KernelData.allocateZeroed KernelData.allocate
  dsimp only
  refine (RefKept.of_fields (u := { k with backing := _ })).trans
    (RefKept.mapRegion _ _ _ _ _ (fun n h => small n ?_))
  exact ⟨h.tree, h.cwd, h.opened, h.spaces, h.execs⟩

/-- Copy (`KernelFrame.ForkCopy.duplicate_regions`): `fork` keeps every region, unlocked. -/
theorem duplicate_regions (sp : AddressSpace) (old : BackingStore) :
    (sp.duplicate old).1.regions = sp.regions.map (fun _ r => {r with locked := false}) := by
  unfold AddressSpace.duplicate
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  apply List.foldlRecOn (motive := fun acc : AddressSpace × BackingStore =>
    acc.1.regions = sp.regions.map (fun _ r => {r with locked := false})) _ _ rfl
  rintro ⟨ch,st⟩ ih ⟨page,d⟩ _
  dsimp only [Id.run, pure]
  repeat' first | exact ih | split

/-- Copy (`Forks.duplicate_executable`). -/
theorem duplicate_executable (space : AddressSpace) (backing : BackingStore) :
    (space.duplicate backing).1.executable = space.executable := by
  unfold AddressSpace.duplicate
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  refine List.foldlRecOn
    (motive := fun p : AddressSpace × BackingStore => p.1.executable = space.executable) _ _ rfl
    (fun state kept item _ => ?_)
  obtain ⟨child, store⟩ := state
  dsimp only [Id.run, pure, bind] at kept ⊢
  repeat' first
    | exact kept
    | split

theorem duplicate_interpreter (space : AddressSpace) (backing : BackingStore) :
    (space.duplicate backing).1.interpreter = space.interpreter := by
  unfold AddressSpace.duplicate
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  refine List.foldlRecOn
    (motive := fun p : AddressSpace × BackingStore => p.1.interpreter = space.interpreter) _ _ rfl
    (fun state kept item _ => ?_)
  obtain ⟨child, store⟩ := state
  dsimp only [Id.run, pure, bind] at kept ⊢
  repeat' first
    | exact kept
    | split

theorem spaceBelow_duplicate {n : Nat} {sp : AddressSpace} (old : SpaceBelow n sp) (b : BackingStore) :
    SpaceBelow n (sp.duplicate b).1 := by
  have h := spaceBelow_mapRegions old (fun _ r => {r with locked := false}) (fun _ _ => rfl)
  refine ⟨fun i eq => h.1 i (by rw [← duplicate_executable sp b]; exact eq),
    fun i eq => h.2.1 i (by rw [← duplicate_interpreter sp b]; exact eq), fun {i r} eq => ?_⟩
  rw [duplicate_regions] at eq
  exact h.2.2 eq

theorem spaceBelow_of_present {n : Nat} {k : KernelData} (old : BoundedReferences n k) {id : AddressSpaceId}
    {sp : AddressSpace} (present : k.spaces[id]? = some sp) : SpaceBelow n sp := by
  obtain ⟨exe, interp, reg⟩ := old.spaces (id, sp) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr present)
  exact ⟨exe, interp, fun {i r} hr => reg (i, r) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hr)⟩

/-- `fork`'s new process and its duplicate of the caller's address space. -/
theorem RefKept.forkSpace {k : KernelData} {sp inh : AddressSpace} {bk : BackingStore}
    (present : k.currentSpace? = some sp) (hd : sp.duplicate k.backing = (inh, bk))
    (groupId : ProcessId) (group : Process) (spaceId : AddressSpaceId) :
    RefKept k
      { k with
        backing := bk
        processes := k.processes.insert groupId group
        spaces := k.spaces.insert spaceId inh
        time.observations := k.time.observations.erase (.processCpu groupId) } := by
  refine ⟨fun ⟨old, vs⟩ => ⟨rfl, ⟨old.tree, old.cwd, old.opened, ?_, old.execs⟩,
    vsock_of_sockets rfl vs⟩⟩
  unfold KernelData.currentSpace? at present
  obtain ⟨t, _, found⟩ := Option.bind_eq_some_iff.mp present
  have below := spaceBelow_duplicate (spaceBelow_of_present old
    (by simpa only [KernelData.space?, Std.TreeMap.get?_eq_getElem?] using found)) k.backing
  rw [hd] at below
  rintro ⟨sid, s⟩ mem
  have lookup := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  change (k.spaces.insert spaceId inh)[sid]? = some s at lookup
  rw [Std.TreeMap.getElem?_insert] at lookup
  split at lookup
  · cases lookup
    exact ⟨below.1, below.2.1, fun p hp => below.2.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp)⟩
  · exact old.spaces (sid, s) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr lookup)

theorem RefKept.installOpenFile (k : KernelData) (table : FileTableId) (fd : DescriptorNumber)
    (f : OpenFile) (clo : Bool)
    (admissible : ∀ n, BoundedReferences n k → TargetBelow n f.target := by intros; trivial) :
    RefKept k (k.installOpenFile table fd f clo) :=
  ⟨fun old => ⟨rfl, BoundedReferences.install old.1 table fd f clo (admissible _ old.1),
    vsock_of_sockets rfl old.2⟩⟩

theorem RefKept.notifyTty (k : KernelData) (id : TtyId) (events : BitVec 32) :
    RefKept k (k.notifyTty id events) := by
  unfold KernelData.notifyTty
  exact RefKept.mapEpolls _ _

/-- Close a one-step `RefKept k u` frame goal by the field-frame constructors. -/
macro "ref_frame" : tactic => `(tactic| first
  | exact RefKept.refl _
  | exact RefKept.of_fields
  | exact RefKept.openInsert _ _ _
  | exact RefKept.mapEpolls _ _
  | exact RefKept.of_erase
  | exact RefKept.unmapPages _ _ _ _
  | exact RefKept.modifySocket _ _ _ (fun _ h => h)
  | exact RefKept.modifySocket _ _ _ (fun _ _ => ⟨_, rfl⟩)
  | exact RefKept.openModify _ _ _
  | exact RefKept.setOpenFileOffset _ _ _ _
      (by first | exact Files.DescriptorContext.openFilePresent _ | assumption)
  | exact RefKept.splitRange _ _ _ _
  | exact RefKept.installOpenFile _ _ _ _ _
  | exact RefKept.notifyTty _ _ _
  | exact RefKept.protectPages _ _ _ _ _
  | exact RefKept.mapRegion _ _ _ _ _ (fun _ _ => trivial)
  | exact RefKept.mapFreshPages _ _ _ _ _ _ _ (fun _ _ => by first | trivial | (split <;> trivial))
  | exact RefKept.modifySpaceKeep _ _ _ (fun _ _ h => h)
  | ref_vacuous
  | fail "ref_frame: no frame lemma applies")

end ProvableZdr.Gate.Proof.Files.Ref
