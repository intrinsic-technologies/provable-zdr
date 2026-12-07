import ProvableZdr.Gate.Proof.EngineProjection.FilePosition
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DispatchReturn

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk
open Files.WriteActions

/-- Each file a descriptor of the calling task names stays within the signed offset range: a
regular file's recorded `maxBytes` ceiling and a known file's size. lean-x86's
`Lseek.checkedOffset` checks the offset against the ceiling alone (no longer `min` with
`maxFileOffset`), and its `SEEK_DATA`/`SEEK_HOLE` results are bounded by the file's size alone, so
`lseek` keeps offsets signed only on such files. -/
def SeekLimits (k : KernelData) : Prop :=
  ∀ {table n entry f inode}, k.currentFileTable? = some table →
    table.descriptors.get? n = some entry → k.openFiles.openFiles.get? entry.openFileId = some f →
    f.target = .file inode →
      (∀ {md b}, k.fileSystem.metadata.get? inode = some md → md.kind = .regular →
        md.maxBytes.toOption = some b → MaxBytesBounds.high b ≤ maxFileOffset) ∧
      ∀ {size pages}, k.fileSystem.contents.get? inode = some (.known size pages) → size ≤ maxFileOffset

private structure State (k : KernelData) : Prop where
  bounded : Bounded k.openFiles
  limits : SeekLimits k

/-- An offset update keeps every description's target, the tables and the metadata. -/
private theorem limitsOffset {k : KernelData} (old : SeekLimits k) {oid : OpenFileId} {file : OpenFile}
    (found : k.openFiles.openFiles.get? oid = some file) (n : Nat) :
    SeekLimits (k.setOpenFileOffset oid file n) := by
  intro table m entry f inode cur listed row target
  simp only [KernelData.setOpenFileOffset, OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert] at row
  split at row
  · rename_i eq
    obtain rfl : oid = entry.openFileId := Std.LawfulEqCmp.eq_of_compare eq
    cases row
    exact old cur listed found target
  · exact old cur listed (by simpa only [Std.TreeMap.get?_eq_getElem?] using row) target

private theorem boundedResult {k table} (d : DescriptorContext k table) (n : Nat) (h : State k)
    (bound : ∀ inode, d.openFile.target = .file inode → n ≤ maxFileOffset) :
    KernelKeeps State (applyEffect ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.seekResult) k d n)) :=
  KernelKeeps.effect (base := State) ⟨insert h.bounded d.entry.openFileId {d.openFile with offset := n} bound,
    limitsOffset h.limits d.openFilePresent n⟩

/-- The table `getFileTable` returns is the calling task's in the kernel the call read. -/
private theorem tableAt {α} {g : Context → FileTable → SysM α}
    (rest : ∀ c table, State c.kernel → c.kernel.currentFileTable? = some table → KernelKeeps State (g c table)) :
    KernelKeeps State (get >>= fun c => getFileTable >>= g c) := by
  intro ctx next value pre ran
  obtain ⟨table, mid, got, tail⟩ := ProvableZdr.Gate.Proof.run_bind_ok (Transfers.run_get_bind ran)
  obtain ⟨rfl, link⟩ := Transfers.run_getFileTable got
  exact rest _ table pre link pre tail

/-- A required record continues with the value the record holds. -/
private theorem boundsBind {β} {r : Recorded MaxBytesBounds} {fact : MissingFact} {f : MaxBytesBounds → SysM β}
    (rest : ∀ b, r.toOption = some b → KernelKeeps State (f b)) : KernelKeeps State (r.require fact >>= f) := by
  intro ctx next value pre ran
  obtain ⟨b, mid, got, tail⟩ := ProvableZdr.Gate.Proof.run_bind_ok ran
  have found : r.toOption = some b ∧ mid = ctx := by
    unfold Recorded.require liftRequire Recorded.requireExcept at got
    unfold Recorded.toOption
    split at got
    · rename_i value eq
      split at eq
      · cases eq
        cases got
        exact ⟨by assumption, rfl⟩
      · cases eq
    · cases got
  obtain ⟨known, rfl⟩ := found
  exact rest b known pre tail

/-- The ceiling of the regular file a descriptor of the calling task names. -/
private theorem capOf {k table} (file : FileContext k table) (h : State k) (link : k.currentFileTable? = some table)
    (regular : file.metadata.kind = .regular) {b : MaxBytesBounds} (known : file.metadata.maxBytes.toOption = some b) :
    b.high ≤ maxFileOffset :=
  (h.limits link file.descriptorPresent file.openFilePresent file.targetIsFile).1 file.metadataPresent regular known

private theorem driverResult {k table} (d : DescriptorContext k table) {method}
    (choice : FileOperations.llseekRoute d = .method method) (n : Nat) (h : State k) :
    KernelKeeps State (applyEffect ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.seekResult) k d n)) := by
  apply boundedResult d n h
  intro inode regular
  simp [FileOperations.llseekRoute,regular] at choice

local macro "position_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Procs.action_read Reads.table
  | with_reducible apply Procs.action_read (Reads.descriptor ..)
  | with_reducible apply Procs.action_read ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessSeek ProvableZdr.Gate.Proof.Procs.Seek.metadata) _)
  | with_reducible apply Procs.action_read ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessSeek ProvableZdr.Gate.Proof.Procs.Seek.choice) _ _ _)
  | with_reducible apply KernelKeeps.required
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

private theorem basic {k table} (d : DescriptorContext k table) (bounds base shifted) (h : State k)
    (cap : MaxBytesBounds.high bounds ≤ maxFileOffset) :
    KernelKeeps State ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.seekBasic)
      k d bounds base shifted) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.seekBasic))))
  repeat' first | exact boundedResult d _ h (fun _ _ => checked (maximum := bounds.high) (base := base) (shifted := shifted) (by assumption) cap) | exact KernelKeeps.effect h | position_step

/-- The size of the known regular file a search runs on. -/
private theorem sizeBound {k table} (c : Lseek.SearchContext k table) (h : State k)
    (link : k.currentFileTable? = some table) : c.size ≤ maxFileOffset :=
  (h.limits link c.descriptorPresent c.openFilePresent c.targetIsFile).2 c.contentsPresent

private theorem searchResult {k table} (c : Lseek.SearchContext k table) {w}
    (picked : Lseek.Choice k c w) (h : State k) (link : k.currentFileTable? = some table) :
    KernelKeeps State (applyEffect (Lseek.effect k c picked)) := by
  cases picked <;> first | exact KernelKeeps.effect h | skip
  case dataFound result =>
    apply boundedResult c.toDescriptorContext _ h
    intro _ _
    have allowed := result.allowed
    simp only [Lseek.DataResultAllowed,Lseek.SearchContext.dataResultAllowed,Bool.and_eq_true,decide_eq_true_eq] at allowed
    exact Nat.le_trans (Nat.le_of_lt allowed.1.2) (sizeBound c h link)
  case holeFound result =>
    apply boundedResult c.toDescriptorContext _ h
    intro _ _
    have allowed := result.allowed
    simp only [Lseek.HoleResultAllowed,Lseek.SearchContext.holeResultAllowed,Bool.and_eq_true,decide_eq_true_eq] at allowed
    exact Nat.le_trans allowed.1.2 (sizeBound c h link)

private theorem search {k table} (file : FileContext k table) (args w) (h : State k)
    (link : k.currentFileTable? = some table) :
    KernelKeeps State ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.executeSearch) k file args w) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.executeSearch))))
  unfold deviceNodeGap
  repeat' first | with_reducible apply searchResult _ _ h link | position_step

set_option maxHeartbeats 1500000 in
/-- SEEK_SET, SEEK_CUR, SEEK_END, SEEK_DATA and SEEK_HOLE all keep inode
offsets signed. Device seek methods cannot update an inode description. -/
theorem seekBody (args : Lseek.Arguments) :
    KernelKeeps (fun k => Bounded k.openFiles ∧ SeekLimits k) (Lseek.execute args) := by
  suffices kept : KernelKeeps State (Lseek.execute args) from
    fun {_ _ _} old ran => have after := kept ⟨old.1,old.2⟩ ran; ⟨after.bounded,after.limits⟩
  unfold Lseek.execute deviceNodeGap
  repeat' first
    | with_reducible exact Procs.action_read ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessSeek ProvableZdr.Gate.Proof.Procs.Seek.route) _ (by assumption))
    | with_reducible apply search _ _ _ (by assumption) link
    | with_reducible exact basic _ _ _ _ (by assumption) (capOf _ (by assumption) link (by assumption) known)
    | with_reducible apply driverResult _ (by assumption) _ (by assumption)
    | exact KernelKeeps.effect (by assumption)
    | with_reducible refine tableAt (fun _ table h link => ?_)
    | with_reducible refine boundsBind (fun bounds known => ?_)
    | with_reducible refine Procs.action_inspect _ (fun _ h => ?_)
    | position_step

/-- The driver-release wrapper also preserves the bound on a dispatched seek. -/
theorem seek {k : KernelData} {raw answers cpu result} (old : Bounded k.openFiles) (limits : SeekLimits k)
    (free : VM.NoKvm k) (ran : Syscalls.execute k 8 raw answers cpu = .ok result) :
    Bounded result.kernel.openFiles := by
  let R (u : KernelData) := State u ∧ VM.NoKvm u
  have no : KernelKeeps VM.NoKvm (Lseek.execute (Lseek.Arguments.decode raw)) := Procs.Seek.body_preserves
    (fun {g id f} (prior : VM.NoKvm g) hit n =>
      VM.noKvm_setOpenFileOffset prior id f n (prior.files _ _ hit)) (Lseek.Arguments.decode raw)
  have both : KernelKeeps R (Lseek.execute (Lseek.Arguments.decode raw)) := by
    intro ctx last val prior body
    have kept := seekBody _ ⟨prior.1.bounded,prior.1.limits⟩ body
    exact ⟨⟨kept.1,kept.2⟩,no prior.2 body⟩
  intro id f inode row target
  exact (returning_noKvm (R := R) (f := fun a => Lseek.execute (.decode a))
    ⟨⟨old,limits⟩,free⟩ (fun h => h.2) rfl both ran).1.bounded row target

end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
