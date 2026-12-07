import LinuxUserProofs.VM.OpenFresh
import ProvableZdr.Gate.Frozen

namespace ProvableZdr.Gate.Proof.Cleanup
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The release wrapper's immediate arguments decoded by Linux's sys_open. -/
def truncateRequest := (Open.Arguments.mk 0x4070ef 0x80201 0).toRequest

theorem truncate_request_flags : truncateRequest.pathAddress = 0x4070ef ∧
    truncateRequest.writes = true ∧ truncateRequest.creates = false ∧
    truncateRequest.truncates false = true ∧ truncateRequest.mode = 0 ∧
    truncateRequest.flags &&& OpenFlags.O_CLOEXEC ≠ 0 := by decide +kernel

/-- No file index is inside a zero-length file. Synchronizing existing child
mappings can drop their backing, but cannot allocate a new file page. -/
private theorem fillHoles_empty (k : KernelData) (id : FileId) (indices : List Nat) {pages}
    (empty : k.fileSystem.contents.get? id = some (.known 0 pages)) :
    k.fillHoles id indices = k := by
  induction indices with
  | nil => rfl
  | cons n rest ih =>
    unfold KernelData.fillHoles
    simp only [List.foldl_cons, empty, show BackingStore.pageCount 0 = 0 by rfl,
      Nat.zero_le, decide_true, Bool.true_or, ↓reduceIte]
    exact ih

private theorem sync_empty (k : KernelData) (id : FileId) {pages}
    (empty : k.fileSystem.contents.get? id = some (.known 0 pages)) :
    (k.syncFile id).fileSystem.contents.get? id = some (.known 0 pages) ∧
      (k.syncFile id).fileTables = k.fileTables := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact ⟨empty, rfl⟩
  · simp only [fillHoles_empty k id _ empty, empty, and_true]

private theorem truncate_contents_zero (k : KernelData) (id : FileId) {contents}
    (present : k.fileSystem.contents.get? id = some contents) :
    ∃ pages, (k.truncateFileContents id 0).fileSystem.contents.get? id = some (.known 0 pages) ∧
      (k.truncateFileContents id 0).fileTables = k.fileTables := by
  obtain ⟨backing, pages, resize⟩ : ∃ backing pages,
      contents.truncate k.backing 0 = (backing, .known 0 pages) := by
    cases contents with
    | unknown _ => exact ⟨_, _, rfl⟩
    | known len pages =>
      by_cases h : len ≤ 0 <;> simp only [FileContents.truncate, h, ↓reduceIte] <;>
        exact ⟨_, _, rfl⟩
  refine ⟨pages, ?_⟩
  unfold KernelData.truncateFileContents
  rw [present]
  simp only [resize]
  exact sync_empty _ _ (by simp [FileSystem.setContents, Std.TreeMap.get?_eq_getElem?])

/-- At a successful `Choice.openedExisting` of /m (inode 7), the return value is
the reserved descriptor number and the resulting length is zero, including when an
address space still maps it. The kernel may start from unknown file bytes. -/
theorem opened_model_empty {k : KernelData} {rs : Open.Resources}
    {reservation path copied md target afterLookup opened openedKernel opening contents}
    (regular : md.kind = FileKind.regular)
    (node : openedKernel.fileSystem.isDeviceNode 7 = false)
    (present : openedKernel.fileSystem.contents.get? 7 = some contents) :
    let result := Open.effect k rs truncateRequest
      (.openedExisting reservation path copied 7 md target afterLookup opened openedKernel opening)
    result.value = BitVec.ofNat 64 reservation.descriptor ∧
      ∃ pages, result.kernel.fileSystem.contents.get? 7 = some (.known 0 pages) := by
  constructor
  · rfl
  · change (∃ pages, (if truncateRequest.truncates (openedKernel.fileSystem.isDeviceNode 7) &&
        md.kind == .regular then openedKernel.truncateFile 7 0 rs.credentials else openedKernel
      ).fileSystem.contents.get? 7 = some (.known 0 pages))
    rw [node, regular]
    change ∃ pages, (openedKernel.truncateFile 7 0 rs.credentials).fileSystem.contents.get? 7 =
      some (.known 0 pages)
    unfold KernelData.truncateFile
    rw [present]
    obtain ⟨pages, empty, _⟩ := truncate_contents_zero _ _ present
    exact ⟨pages, empty⟩

/-- The retry open never creates an inode, including when the final path component is absent. -/
theorem truncate_not_creatable {k rs path parent name md} :
    Open.lookup k rs truncateRequest path ≠ .creatable parent name md := by
  intro target
  unfold Open.lookup at target
  have noCreate := truncate_request_flags.2.2.1
  simp only [noCreate, Bool.not_false, ↓reduceIte, Bool.false_and, Bool.false_or] at target
  repeat' first | contradiction | split at target

open scoped LinuxUserProofs.VM.FileTableOrder in
private theorem installed_descriptor {k : KernelData} {table : FileTableId} {files : FileTable}
    (lookup : k.fileTable? table = some files) (fd : DescriptorNumber) (file : OpenFile) :
    let after := k.installOpenFile table fd file true
    ∃ t id, after.fileTable? table = some t ∧
      t.descriptors.get? fd = some ⟨id, true⟩ ∧ after.openFiles.openFiles.get? id = some file := by
  refine ⟨files.insert fd ⟨k.freshOpenFile, true⟩, k.freshOpenFile, ?_, ?_, ?_⟩
  · change (k.fileTables.modify table _).get? table = _
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify_self, ← Std.TreeMap.get?_eq_getElem?]
    change k.fileTables.get? table = some files at lookup
    rw [lookup, Option.map_some]
  · simp [FileTable.insert, Std.TreeMap.get?_eq_getElem?]
  · simp [KernelData.installOpenFile, Std.TreeMap.get?_eq_getElem?]

/-- After pathname resolution, each accepted truncation choice either installs the
reserved descriptor on the empty file or returns an error. A late error can already
have changed the length, even though no descriptor was installed. -/
theorem truncate_choice_outcome {k : KernelData} {rs : Open.Resources}
    (files : k.fileTable? rs.fileTableId = some rs.fileTable)
    (target : ∀ path, Open.prepare k rs truncateRequest = .ready path → ∀ file md,
      Open.lookup k rs truncateRequest path = .existing file md → file = 7 ∧ md.kind = .regular ∧
      k.fileSystem.isDeviceNode file = false ∧ (k.fileSystem.contents.get? file).isSome = true)
    (choice : Open.Choice k rs truncateRequest) :
    let r := Open.effect k rs truncateRequest choice
    (∃ fd : DescriptorReservation rs.fileTable rs.descriptorLimit 0,
      r.value = BitVec.ofNat 64 fd.descriptor ∧
      (∃ pages, r.kernel.fileSystem.contents.get? 7 = some (.known 0 pages)) ∧
      ∃ t id, r.kernel.fileTable? rs.fileTableId = some t ∧ t.descriptors.get? fd.descriptor = some ⟨id,true⟩ ∧
        r.kernel.openFiles.openFiles.get? id = some ⟨.file 7,0,Open.openStatus truncateRequest.flags⟩) ∨
    ∃ err : Errno, r.value = err.result ∧
      (r.kernel = k ∨ r.kernel = k.truncateFileContents 7 0) := by
  cases choice with
  | created _ _ _ _ _ _ lookup _ _ => exact (truncate_not_creatable lookup).elim
  | openedExisting fd path copied file md lookup checked opened after opening =>
    obtain ⟨rfl, regular, node, existsContents⟩ := target path copied file md lookup
    obtain ⟨contents, present⟩ := Option.isSome_iff_exists.mp existsContents
    have openedPair : OpenTarget.file 7 = opened ∧ k = after := by
      simpa [Open.openTarget, regular, show truncateRequest.pathOnly = false from rfl] using opening
    obtain ⟨rfl,rfl⟩ := openedPair
    have old := opened_model_empty (reservation := fd) (copied := copied) (target := lookup) (afterLookup := checked)
      (opening := opening) regular node present
    refine .inl ⟨fd,old.1,old.2,?_⟩
    let trunc := k.truncateFile 7 0 rs.credentials
    have tables : trunc.fileTables = k.fileTables := by
      unfold trunc KernelData.truncateFile
      rw [present]
      exact (truncate_contents_zero k 7 present).choose_spec.2
    have installed := installed_descriptor (k := trunc) (table := rs.fileTableId)
      (by simpa only [KernelData.fileTable?, tables] using files) fd.descriptor ⟨.file 7,0,Open.openStatus truncateRequest.flags⟩
    change (let truncated := if truncateRequest.truncates (k.fileSystem.isDeviceNode 7) && md.kind == .regular then trunc else k
            let after := truncated.installOpenFile rs.fileTableId fd.descriptor ⟨.file 7,0,Open.openStatus truncateRequest.flags⟩ true
            ∃ t id, after.fileTable? rs.fileTableId = some t ∧ t.descriptors.get? fd.descriptor = some ⟨id,true⟩ ∧
              after.openFiles.openFiles.get? id = some ⟨.file 7,0,Open.openStatus truncateRequest.flags⟩)
    rw [node, regular]
    exact installed
  | failed err why =>
    refine .inr ⟨err, rfl, ?_⟩
    cases why <;> try exact .inl rfl
    case createdAfterLookup => exact (truncate_not_creatable ‹Open.lookup _ _ truncateRequest _ = .creatable _ _ _›).elim
    case truncation path copied file md lookup _ _ _ state =>
      cases state with
      | unchanged => exact .inl rfl
      | sizeChanged =>
        have eq := (target path copied file md lookup).1
        subst file
        exact .inr rfl

end ProvableZdr.Gate.Proof.Cleanup
