import ProvableZdr.Llama2c.ReadCheckpoint.ReopenDescriptor
import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.MmapFile

/-!
# The reopened checkpoint description as `__mmap`'s `Source`

`Opened k ckpt`: fd 3 of the current table names the release description `releaseFile ckpt`
(read-only, offset 0). The successful branch of `OpenEntry.Returned` establishes it
(`opened_of_returned`); phase changes, backing changes and timer-free expiries keep it. With the
checkpoint file's launch facts (`FilesAre.ckptFile`, a body of the published length) and no
charge gap, it gives `MmapFile`'s `Source` (`source`).
-/

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.ReadCheckpoint.Mmap

/-- fd 3 of the current table is the reopened read-only checkpoint description. -/
def Opened (k : KernelData) (ckpt : FileId) : Prop :=
  ∃ table entry, k.currentFileTable? = some table ∧ table.descriptors.get? 3 = some entry ∧
    k.openFiles.openFiles.get? entry.openFileId = some (OpenLookup.releaseFile ckpt)

theorem Opened.descriptorIs {k ckpt} (h : Opened k ckpt) : DescriptorIs k 3 (.file ckpt) := by
  obtain ⟨table, entry, sel, d, o⟩ := h
  exact ⟨table, entry, _, sel, d, o, rfl⟩

/-- Opened survives a change that keeps the current file table and the open-file table. -/
theorem Opened.of_eq {k k' ckpt} (h : Opened k ckpt) (tbl : k'.currentFileTable? = k.currentFileTable?)
    (files : k'.openFiles = k.openFiles) : Opened k' ckpt := by
  obtain ⟨table, entry, sel, d, o⟩ := h
  exact ⟨table, entry, tbl.trans sel, d, files ▸ o⟩

theorem Opened.setTask {k ckpt t task} (h : Opened k ckpt) (cur : k.current = some t) (found : k.task? t = some task)
    (phase : Task.Phase) : Opened (k.setTask t {task with phase}) ckpt := by
  have ct : k.currentTask? = some task := by simp [KernelData.currentTask?, cur, found]
  have ct' : (k.setTask t {task with phase}).currentTask? = some {task with phase} := by
    simp [KernelData.currentTask?, cur, task?_setTask]
  have tbl : (k.setTask t {task with phase}).currentFileTable? = k.currentFileTable? := by
    simp only [KernelData.currentFileTable?, ct, ct']; rfl
  exact h.of_eq tbl rfl

theorem Opened.backing {k ckpt} (h : Opened k ckpt) (b : BackingStore) : Opened {k with backing := b} ckpt :=
  h.of_eq rfl rfl

private theorem ftCompare (a b : FileTableId) : compare a b=compare a.val b.val := by
  cases a; cases b; simp [compare,instOrdFileTableId.ord]

local instance : Std.TransCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_swap := by intros; simp only [ftCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by intros; simp only [ftCompare] at *; exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

local instance : Std.LawfulEqCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_of_compare := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg FileTableId.mk ((Std.compare_eq_iff_eq).mp ((ftCompare _ _).symm.trans h))

private theorem installedTable {k : KernelData} {task : Task} {table : FileTable}
    (ht : k.currentTask?=some task) (tab : k.currentFileTable?=some table) (fd : Nat) (id : FileId) :
    (k.installOpenFile task.fileTable fd (OpenLookup.releaseFile id) false).currentFileTable?=
      some (table.insert fd ⟨k.freshOpenFile,false⟩) := by
  let dst := k.installOpenFile task.fileTable fd (OpenLookup.releaseFile id) false
  have task' : dst.currentTask?=some task := ht
  change dst.currentFileTable?=_
  simp only [KernelData.currentFileTable?,task',Option.bind_some]
  simp only [KernelData.currentFileTable?,ht,Option.bind_some,KernelData.fileTable?] at tab
  change (k.fileTables.modify task.fileTable _).get? task.fileTable=_
  rw [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify]
  simp only [Std.ReflCmp.compare_self,↓reduceIte,←Std.TreeMap.get?_eq_getElem?,tab,Option.map_some]

/-- The fd-3 branch of the reopen installs the release description. -/
theorem opened_of_returned {k ckpt tok v dst table} (r : OpenEntry.Returned k false ckpt tok v dst)
    (ok : ¬Musl.ErrorResult v) (tab : k.currentFileTable? = some table) : Opened dst ckpt := by
  rcases r with ⟨err, rfl, -⟩ | ⟨-, -, -, task, ct, rfl⟩
  · exact (ok (Musl.errorResult_result err)).elim
  · refine ⟨_, ⟨k.freshOpenFile, false⟩, installedTable ct tab 3 ckpt, ?_, ?_⟩
    · change (table.descriptors.insert 3 _).get? 3 = _; simp
    · change (k.openFiles.openFiles.insert _ _).get? _ = _; simp

/-- No charge gap under the launch's overcommit mode. -/
theorem charge_of_overcommit {k : KernelData} {mode : OvercommitMode} (file : FileId)
    (h : k.overcommit = .known mode) (ok : mode.pageChargeSucceeds = true) : Mmap.chargeGap? k file = none := by
  unfold Mmap.chargeGap?
  split
  · split
    · rfl
    · rw [h]
      change (if mode.pageChargeSucceeds then none else some _) = none
      rw [ok]
      rfl
  · rfl

open LinuxUser.Loader in
/-- Every successfully loaded launch has an overcommit mode that accepts a single-page charge. -/
theorem charge_of_load {p : Machine.Platform} {program : Executable} {input : Input}
    {launch : Launch} {choice : Choice} {tid : Tid} {s : KernelState}
    (loaded : Loader.load p program input launch choice tid = .ok s) (file : FileId) :
    Mmap.chargeGap? s.external file = none := by
  -- Whatever interpreter the loader opens, the launch checks come first.
  obtain ⟨_, checks⟩ := failure_of_load loaded
  obtain ⟨_, rfl⟩ := load_ok_build loaded
  have early : (layout program input launch choice).launchFailure program input launch = none := by
    unfold Loader.failure Layout.failure at checks
    split at checks
    · cases checks
    · assumption
  have host : hostFailure launch.host = none :=
    List.findSome?_eq_none_iff.mp early _ (.tail _ (.head _))
  have allowed : launch.host.overcommit = 0 ∨ launch.host.overcommit = 1 := by
    rcases mode : launch.host.overcommit with _ | n
    · exact Or.inl rfl
    cases n with
    | zero => exact Or.inr rfl
    | succ n =>
      cases n <;> simp [hostFailure, List.findSome?_eq_none_iff, failsIf, mode,
        OvercommitMode.ofSetting?] at host
  rcases allowed with heuristic | always
  · apply charge_of_overcommit file (mode := .heuristic) _ rfl
    change Recorded.ofOption (OvercommitMode.ofSetting? launch.host.overcommit) = _
    rw [heuristic]; rfl
  · apply charge_of_overcommit file (mode := .always) _ rfl
    change Recorded.ofOption (OvercommitMode.ofSetting? launch.host.overcommit) = _
    rw [always]; rfl

/-- **`__mmap`'s `Source`** from the reopened description. -/
theorem source {s₀ : KernelState} {tid body ckpt tok} (files : Spec.Llama2c.FilesAre s₀ tid body ckpt tok)
    (len : body.length = Spec.Llama2c.bodyLen) {k : KernelData} (fs : k.fileSystem = s₀.external.fileSystem)
    (charge : Mmap.chargeGap? k ckpt = none) (h : Opened k ckpt) : Nonempty (Source k) := by
  obtain ⟨table, entry, sel, atFd, atId⟩ := h
  obtain ⟨md, pages, hmd, kind, tmpfs, -, -, -, -, -, contents, dense, -⟩ := files.ckptFile
  have lenEq : (Spec.Llama2c.ckptBytes body).length = Spec.Llama2c.ckptLen := by
    have hl : Spec.Llama2c.header.length = Spec.Llama2c.hdrLen := by decide +kernel
    simp [Spec.Llama2c.ckptBytes, Spec.Llama2c.ckptLen, len, hl]
  rw [lenEq] at contents dense
  let fc : FileContext k table :=
    ⟨⟨3, entry, OpenLookup.releaseFile ckpt, atFd, atId⟩, ckpt, md, rfl, by rw [fs]; exact hmd⟩
  exact ⟨⟨table, sel, fc, rfl, rfl, kind, tmpfs, pages, by rw [fs]; exact contents, dense, charge⟩⟩

theorem openResult_of_error {x : BitVec 64} (h : Musl.ErrorResult x) : Musl.openResult x = x := by
  unfold Musl.openResult; unfold Musl.ErrorResult at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  simp [BitVec.toNat_setWidth, BitVec.msb_eq_decide, BitVec.lt_def] at *
  split <;> omega

/-- **What the reopen leaves for the caller**, from `openReturned`'s conclusion at a quiet entry:
the kernel facts the later calls read, every 8 bytes apart from the wrapper frame (and, on an
error, the `errno` slot), and on success fd 3 naming the checkpoint. -/
theorem openOutcome {ckpt tok : FileId} {c : CFG.Values Value Reg.count × KernelData}
    {o : CFG.Output Value KernelData Reg.count} {t : Tid} {task : Task} {phase : Task.Phase} {s : KernelState}
    {value : BitVec 64} {k' : KernelData} {table : FileTable}
    (cur : c.2.current = some t) (found : c.2.task? t = some task)
    (hs : s.external = {c.2.setTask t {task with phase} with backing := s.external.backing})
    (before : Musl.CallsKeptApart c.2 s.external t id [Musl.wrapperFrame c.1 Musl.openDepth])
    (ret : OpenEntry.Returned s.external false ckpt tok value k')
    (wr : Musl.WrapperReturned c.1 c.2 Musl.openDepth (Musl.openResult value) k' t o)
    (quiet : NoArmedTimer c.2) (tab : c.2.currentFileTable? = some table) :
    NoArmedTimer o.store ∧ o.store.fileSystem = c.2.fileSystem ∧ o.store.hostFacts.settings = c.2.hostFacts.settings ∧
      Memory.space o.store = Memory.space c.2 ∧ o.store.current = c.2.current ∧
      (∀ a : BitVec 64, a.toNat + 8 ≤ Memory.userLimit →
        Apart c.2 a 8 (Musl.wrapperFrame c.1 Musl.openDepth).1 (Musl.wrapperFrame c.1 Musl.openDepth).2 →
        (Musl.ErrorResult (Musl.openResult value) → Apart c.2 a 8 (Musl.errnoSlotOf c.1 c.2) 4) →
        memLoad o.store a 64 = memLoad c.2 a 64) ∧
      (¬Musl.ErrorResult (Musl.openResult value) → value = 3 ∧ Opened o.store ckpt) := by
  have ntS : NoArmedTimer s.external := by rw [hs]; exact quiet
  have ntK := Fopen.quiet ret ntS
  have mem := Fopen.memory ret
  obtain ⟨task₂, phase₂, found₂, ho⟩ := keptQuiet wr.2.2.2.2 ntK
  have sp₀ : (c.2.setTask t {task with phase}).currentSpace? = c.2.currentSpace? :=
    currentSpace_setTask_of_found _ t task _ found rfl
  have spS : s.external.currentSpace? = c.2.currentSpace? := by rw [hs]; exact sp₀
  have curS : s.external.current = some t := by rw [hs]; exact cur
  have curK : k'.current = some t := mem.1.trans curS
  have spK : k'.currentSpace? = c.2.currentSpace? := mem.2.2.2.2.2.trans spS
  have spO : o.store.currentSpace? = c.2.currentSpace? := by
    rw [ho]; exact (currentSpace_setTask_of_found _ t task₂ {task₂ with phase := phase₂} found₂ rfl).trans spK
  have fsK : k'.fileSystem = s.external.fileSystem ∧ k'.hostFacts.settings = s.external.hostFacts.settings := by
    rcases ret with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have viewK : Memory.space k' = Memory.space c.2 := by unfold Memory.space; rw [spK]
  refine ⟨by rw [ho]; exact ntK, ?_, ?_, by unfold Memory.space; rw [spO], ?_, ?_, ?_⟩
  · rw [ho]; exact fsK.1.trans (by rw [hs]; rfl)
  · rw [ho]; exact fsK.2.trans (by rw [hs]; rfl)
  · rw [ho]; exact curK.trans cur.symm
  · intro a low frame errno
    have l1 : memLoad o.store a 64 = memLoad k' a 64 := by
      apply wr.2.2.2.2.2 a low
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Apart.of_space' viewK frame
      · unfold Musl.errnoWrites at hw
        split at hw
        · obtain rfl := List.mem_singleton.mp hw; exact Apart.of_space' viewK (errno (by assumption))
        · cases hw
    have l2 : memLoad k' a 64 = memLoad s.external a 64 :=
      Musl.memLoad_of_memory mem.2.2.2.2.2 mem.2.2.2.1 a 64
    exact l1.trans (l2.trans (before.2 a low (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw; exact frame)))
  · intro ok
    have ct : c.2.currentTask? = some task := by simp [KernelData.currentTask?, cur, found]
    have ct' : (c.2.setTask t {task with phase}).currentTask? = some {task with phase} := by
      simp [KernelData.currentTask?, cur, task?_setTask]
    have tbl : s.external.currentFileTable? = some table := by
      rw [hs]; exact (show (c.2.setTask t {task with phase}).currentFileTable? = c.2.currentFileTable? by
        simp only [KernelData.currentFileTable?, ct, ct']; rfl).trans tab
    have opened := opened_of_returned ret (fun e => ok (by rw [openResult_of_error e]; exact e)) tbl
    refine ⟨?_, ?_⟩
    · rcases ret with ⟨err, rfl, -⟩ | ⟨rfl, -⟩
      · exact (ok (by rw [openResult_of_error (Musl.errorResult_result err)]; exact Musl.errorResult_result err)).elim
      · rfl
    · rw [ho]; exact (opened.setTask curK found₂ phase₂).backing _

end ProvableZdr.Llama2c.ReadCheckpoint
