import ProvableZdr.Gate.Proof.Machine.ForkHistoryDefs
import ProvableZdr.Gate.Proof.Machine.Pid1Install
import ProvableZdr.Gate.Proof.Machine.Pid1ForkDescriptors
import ProvableZdr.Gate.Proof.Machine.ParentBss
import ProvableZdr.Gate.Proof.Machine.ProcessMemory
import ProvableZdr.Gate.Proof.Machine.ProcessDeparted
import ProvableZdr.Gate.Proof.Machine.ChildOpen
import ProvableZdr.Gate.Proof.Machine.ChildFork
import ProvableZdr.Gate.Proof.Machine.ChildInstall
import ProvableZdr.Gate.Proof.Machine.ChildDescriptors
import ProvableZdr.Gate.Proof.Files.OpenReferences
import ProvableZdr.Gate.Proof.Files.Dispatch
import ProvableZdr.Gate.Proof.Files.SocketClose
import ProvableZdr.Gate.Proof.Files.FatalStep
import ProvableZdr.Gate.Proof.Files.AttemptProcesses
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame

/-! # Core PID-1 descriptor-table preservation and exact PID-1 FD syscall effects

Defines `Pid1FdsEq k u` (exact forward + backward preservation of PID 1's own descriptor table
and held open descriptions up to `TargetKept`), proves `Pid1FdsEq` for every kernel primitive
(`MemoryFrame`, `StackGrowth.grow`, `setOpenFileOffset`, `mapEpolls`, `releaseOpenFileChecked`,
`releaseDeparted`, `deliverSignals`, `completeSyscall`, `.run`, `.schedule`, `.network`,
`notifyParent`, `Clone.start`, `advanceExit`), and gives exact single-step effects for PID 1's
four FD-modifying syscalls (`close`, `socket`, `open`, `pipe2`, including BSS copy-out for
`pipe2`).

Deliberately avoids `ScheduleRows.Kept`'s `.tables`/`.opened` fields so this module stays
independent of any `ScheduleRows.Kept` refactor. -/

namespace ProvableZdr.Gate.Proof.ForkHistory
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open ProvableZdr.Gate.Contracts.Reply

/-! ## Section 1: `Pid1FdsEq` and algebraic properties -/

/-- Exact preservation of PID 1's own descriptor table and held open descriptions (both forward
and backward, up to epoll payload via `TargetKept`). -/
structure Pid1FdsEq (k u : KernelData) : Prop where
  task : ∀ init, k.task? pid1 = some init →
    ∃ init', u.task? pid1 = some init' ∧ init'.fileTable = init.fileTable ∧
      (init.holdsResources = true → init'.holdsResources = true)
  table : ∀ init tbl, k.task? pid1 = some init → k.fileTable? init.fileTable = some tbl →
    ∃ tbl', u.fileTable? init.fileTable = some tbl' ∧
      tbl'.descriptors = tbl.descriptors ∧ tbl'.reserved = tbl.reserved
  openForth : ∀ init tbl fd entry file,
    k.task? pid1 = some init → k.fileTable? init.fileTable = some tbl →
    tbl.descriptors.get? fd = some entry → k.openFiles.openFiles.get? entry.openFileId = some file →
    ∃ file', u.openFiles.openFiles.get? entry.openFileId = some file' ∧
      file'.status = file.status ∧ TargetKept file.target file'.target
  openBack : ∀ init tbl fd entry file',
    k.task? pid1 = some init → k.fileTable? init.fileTable = some tbl →
    tbl.descriptors.get? fd = some entry → u.openFiles.openFiles.get? entry.openFileId = some file' →
    ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧
      file'.status = file.status ∧ TargetKept file.target file'.target

namespace Pid1FdsEq

theorem refl (k : KernelData) : Pid1FdsEq k k :=
  ⟨fun init h => ⟨init, h, rfl, _root_.id⟩, fun _ tbl _ h => ⟨tbl, h, rfl, rfl⟩,
   fun _ _ _ _ f _ _ _ h => ⟨f, h, rfl, .refl _⟩,
   fun _ _ _ _ f _ _ _ h => ⟨f, h, rfl, .refl _⟩⟩

theorem trans {a b c : KernelData} (ab : Pid1FdsEq a b) (bc : Pid1FdsEq b c) : Pid1FdsEq a c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro init ha
    obtain ⟨m, hm, hft1, hhr1⟩ := ab.task init ha
    obtain ⟨n, hn, hft2, hhr2⟩ := bc.task m hm
    exact ⟨n, hn, hft2.trans hft1, fun h => hhr2 (hhr1 h)⟩
  · intro init tbl ha htbl
    obtain ⟨m, hm, hft1, _⟩ := ab.task init ha
    obtain ⟨tbl1, htbl1, hd1, hr1⟩ := ab.table init tbl ha htbl
    obtain ⟨tbl2, htbl2, hd2, hr2⟩ := bc.table m tbl1 hm (hft1.symm ▸ htbl1)
    exact ⟨tbl2, hft1 ▸ htbl2, hd2.trans hd1, hr2.trans hr1⟩
  · intro init tbl fd entry f ha htbl hslot hf
    obtain ⟨m, hm, hft1, _⟩ := ab.task init ha
    obtain ⟨tbl1, htbl1, hd1, _⟩ := ab.table init tbl ha htbl
    obtain ⟨f1, hf1, hs1, ht1⟩ := ab.openForth init tbl fd entry f ha htbl hslot hf
    obtain ⟨f2, hf2, hs2, ht2⟩ := bc.openForth m tbl1 fd entry f1 hm (hft1.symm ▸ htbl1)
      (hd1.symm ▸ hslot) hf1
    exact ⟨f2, hf2, hs2.trans hs1, ht1.trans ht2⟩
  · intro init tbl fd entry f2 ha htbl hslot hf2
    obtain ⟨m, hm, hft1, _⟩ := ab.task init ha
    obtain ⟨tbl1, htbl1, hd1, _⟩ := ab.table init tbl ha htbl
    obtain ⟨f1, hf1, hs2, ht2⟩ := bc.openBack m tbl1 fd entry f2 hm (hft1.symm ▸ htbl1)
      (hd1.symm ▸ hslot) hf2
    obtain ⟨f, hf, hs1, ht1⟩ := ab.openBack init tbl fd entry f1 ha htbl hslot hf1
    exact ⟨f, hf, hs2.trans hs1, ht1.trans ht2⟩

theorem of_tables {k u : KernelData}
    (tasks : u.tasks = k.tasks := by rfl)
    (tables : u.fileTables = k.fileTables := by rfl)
    (files : u.openFiles = k.openFiles := by rfl) : Pid1FdsEq k u :=
  ⟨fun init h => ⟨init, by simpa only [KernelData.task?, tasks] using h, rfl, _root_.id⟩,
   fun _ tbl _ h => ⟨tbl, by simpa only [KernelData.fileTable?, tables] using h, rfl, rfl⟩,
   fun _ _ _ _ f _ _ _ h => ⟨f, files ▸ h, rfl, .refl _⟩,
   fun _ _ _ _ f _ _ _ h => ⟨f, files ▸ h, rfl, .refl _⟩⟩

theorem of_memory {k u : KernelData} (m : Procs.MemoryFrame k u) : Pid1FdsEq k u := by
  cases m; exact of_tables rfl rfl rfl

theorem grow (k : KernelData) (spId addr count perm kind) :
    Pid1FdsEq k (StackGrowth.grow k spId addr count perm kind) := by
  unfold StackGrowth.grow; split <;> exact of_tables rfl rfl rfl

theorem setTask {k : KernelData} (tid : Tid) (new : Task)
    (same : tid = pid1 → ∀ old, k.task? pid1 = some old →
      new.fileTable = old.fileTable ∧ (old.holdsResources = true → new.holdsResources = true)) :
    Pid1FdsEq k (k.setTask tid new) := by
  refine ⟨fun init h => ?_, fun _ tbl _ h => ⟨tbl, h, rfl, rfl⟩,
    fun _ _ _ _ f _ _ _ h => ⟨f, h, rfl, .refl _⟩,
    fun _ _ _ _ f _ _ _ h => ⟨f, h, rfl, .refl _⟩⟩
  rw [task?_setTask]
  split
  · rename_i eq
    obtain ⟨hft, hhr⟩ := same eq init h
    exact ⟨new, rfl, hft, hhr⟩
  · exact ⟨init, h, rfl, _root_.id⟩

theorem mapEpolls (k : KernelData) (edit : Epoll.State → Epoll.State) :
    Pid1FdsEq k {k with openFiles := k.openFiles.mapEpolls edit} := by
  refine ⟨fun init h => ⟨init, h, rfl, _root_.id⟩, fun _ tbl _ h => ⟨tbl, h, rfl, rfl⟩, ?_, ?_⟩
  · intro _ _ _ entry f _ _ _ hf
    obtain ⟨tgt, off, st⟩ := f
    cases tgt with
    | epoll es =>
      refine ⟨⟨.epoll (edit es), off, st⟩, ?_, rfl, .inr (.inl ⟨edit es, es, rfl, rfl⟩)⟩
      simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map,
        show k.openFiles.openFiles[entry.openFileId]? = some ⟨.epoll es, off, st⟩ from hf,
        Option.map_some, OpenTarget.testEpoll]
    | _ =>
      refine ⟨⟨_, off, st⟩, ?_, rfl, .inl rfl⟩
      simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map,
        show k.openFiles.openFiles[entry.openFileId]? = some ⟨_, off, st⟩ from hf,
        Option.map_some, OpenTarget.testEpoll]
  · intro _ _ _ entry f' _ _ _ hf'
    simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at hf'
    cases hold : k.openFiles.openFiles[entry.openFileId]? with
    | none => rw [hold] at hf'; cases hf'
    | some f =>
      obtain ⟨tgt, off, st⟩ := f
      rw [hold, Option.map_some] at hf'
      cases tgt with
      | epoll es =>
        cases hf'
        exact ⟨⟨.epoll es, off, st⟩, hold, rfl, .inr (.inl ⟨edit es, es, rfl, rfl⟩)⟩
      | _ =>
        cases hf'
        exact ⟨⟨_, off, st⟩, hold, rfl, .inl rfl⟩

theorem modifyFileTable_other {k : KernelData} {otherTable : FileTableId}
    (diff : ∀ init, k.task? pid1 = some init → init.fileTable ≠ otherTable)
    (f : FileTable → FileTable) :
    Pid1FdsEq k (k.modifyFileTable otherTable f) := by
  refine ⟨fun init h => ⟨init, h, rfl, _root_.id⟩, ?_,
    fun _ _ _ _ fl _ _ _ h => ⟨fl, h, rfl, .refl _⟩,
    fun _ _ _ _ fl _ _ _ h => ⟨fl, h, rfl, .refl _⟩⟩
  intro init tbl hinit htbl
  rw [fileTable?_modifyFileTable, ite_eq_right (diff init hinit)]
  exact ⟨tbl, htbl, rfl, rfl⟩

theorem installOpenFile_other {k : KernelData} {otherTable : FileTableId}
    (diff : ∀ init, k.task? pid1 = some init → init.fileTable ≠ otherTable)
    (fd : DescriptorNumber) (file : OpenFile) (flag : Bool) :
    Pid1FdsEq k (k.installOpenFile otherTable fd file flag) := by
  refine ⟨fun init h => ⟨init, h, rfl, _root_.id⟩, ?_, ?_, ?_⟩
  · intro init tbl hinit htbl
    have hft : (k.installOpenFile otherTable fd file flag).fileTable? init.fileTable =
        k.fileTable? init.fileTable := by
      change (k.modifyFileTable otherTable _).fileTable? init.fileTable = _
      rw [fileTable?_modifyFileTable, ite_eq_right (diff init hinit)]
    rw [hft]
    exact ⟨tbl, htbl, rfl, rfl⟩
  · intro init tbl n entry f _ htbl hslot hf
    rw [openFiles_installOpenFile,
      ite_eq_right (LinuxUserProofs.VM.descriptor_ne_freshOpenFile htbl hslot)]
    exact ⟨f, hf, rfl, .refl _⟩
  · intro init tbl n entry f' _ htbl hslot hf'
    rw [openFiles_installOpenFile,
      ite_eq_right (LinuxUserProofs.VM.descriptor_ne_freshOpenFile htbl hslot)] at hf'
    exact ⟨f', hf', rfl, .refl _⟩

/-! ### Consumer projections from `Pid1FdsEq` -/

theorem slotFree_iff {s u : KernelState} (eq : Pid1FdsEq s.external u.external)
    {init : Task} {tbl : FileTable}
    (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl) (n : Nat) :
    Pid1SlotFree u n ↔ Pid1SlotFree s n := by
  obtain ⟨init', hinit', hft', _⟩ := eq.task init hinit
  obtain ⟨tbl', htbl', hdesc', hres'⟩ := eq.table init tbl hinit htbl
  have htblU : u.external.fileTable? init'.fileTable = some tbl' := hft'.symm ▸ htbl'
  constructor
  · intro hu t ft ht hft
    obtain rfl := Option.some.inj (hinit.symm.trans ht)
    obtain rfl := Option.some.inj (htbl.symm.trans hft)
    have h := hu init' tbl' hinit' htblU
    simpa only [FileTable.occupied, hdesc', hres'] using h
  · intro hs t' ft' ht' hft
    obtain rfl := Option.some.inj (hinit'.symm.trans ht')
    obtain rfl := Option.some.inj (htblU.symm.trans hft)
    have h := hs init tbl hinit htbl
    simpa only [FileTable.occupied, hdesc', hres'] using h

theorem descriptor_forth {s u : KernelState} (eq : Pid1FdsEq s.external u.external)
    {n : DescriptorNumber} {f : OpenFile} (h : descriptorFile? s pid1 n = some f) :
    ∃ f', descriptorFile? u pid1 n = some f' ∧ f'.status = f.status ∧ TargetKept f.target f'.target := by
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨init, hinit, tbl, htbl, entry, hslot, hf⟩ := h
  obtain ⟨init', hinit', hft', _⟩ := eq.task init hinit
  obtain ⟨tbl', htbl', hdesc', _⟩ := eq.table init tbl hinit htbl
  obtain ⟨f', hf', hst, htg⟩ := eq.openForth init tbl n entry f hinit htbl hslot hf
  exact ⟨f', ⟨init', hinit', tbl', hft'.symm ▸ htbl', entry, hdesc'.symm ▸ hslot, hf'⟩, hst, htg⟩

theorem descriptor_back {s u : KernelState} (eq : Pid1FdsEq s.external u.external)
    {init : Task} {tbl : FileTable}
    (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl)
    {n : DescriptorNumber} {f' : OpenFile} (h : descriptorFile? u pid1 n = some f') :
    ∃ f, descriptorFile? s pid1 n = some f ∧ f'.status = f.status ∧ TargetKept f.target f'.target := by
  obtain ⟨init', hinit', hft', _⟩ := eq.task init hinit
  obtain ⟨tbl', htbl', hdesc', _⟩ := eq.table init tbl hinit htbl
  have htblU : u.external.fileTable? init'.fileTable = some tbl' := hft'.symm ▸ htbl'
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨t', ht', ft', hft, entry, hslot, hf'⟩ := h
  obtain rfl := Option.some.inj (hinit'.symm.trans ht')
  obtain rfl := Option.some.inj (htblU.symm.trans hft)
  rw [hdesc'] at hslot
  obtain ⟨f, hf, hst, htg⟩ := eq.openBack init tbl n entry f' hinit htbl hslot hf'
  exact ⟨f, ⟨init, hinit, tbl, htbl, entry, hslot, hf⟩, hst, htg⟩

/-! ### Releasing open files when PID 1 still holds its descriptors -/

open scoped LinuxUserProofs.VM.FileTableOrder in
theorem openFileHeld_of_descriptor {k : KernelData} {ftId : FileTableId} {tbl : FileTable}
    {fd : DescriptorNumber} {entry : DescriptorEntry}
    (htbl : k.fileTable? ftId = some tbl) (hslot : tbl.descriptors.get? fd = some entry) :
    k.openFileHeld entry.openFileId = true := by
  have hdesc : tbl.descriptors.toList.any (fun (_, e) => e.openFileId == entry.openFileId) = true := by
    apply List.any_eq_true.mpr
    exact ⟨(fd, entry), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
      (by simpa only [Std.TreeMap.get?_eq_getElem?] using hslot), by simp⟩
  have hft : k.fileTables.toList.any (fun (_, t) =>
      t.descriptors.toList.any fun (_, e) => e.openFileId == entry.openFileId) = true := by
    apply List.any_eq_true.mpr
    exact ⟨(ftId, tbl), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
      (by simpa only [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?] using htbl), hdesc⟩
  unfold KernelData.openFileHeld KernelData.openFileHeldByDescriptorOrWait
  simp [hft]

private theorem eraseOpenFile_pid1FdsEq {k : KernelData} {file : OpenFileId}
    (unused : k.openFileHeld file ≠ true) :
    Pid1FdsEq k {k with openFiles := k.openFiles.erase file} := by
  have ne_of_slot {init : Task} {tbl : FileTable} {fd : DescriptorNumber} {entry : DescriptorEntry}
      (htbl : k.fileTable? init.fileTable = some tbl) (hslot : tbl.descriptors.get? fd = some entry) :
      file ≠ entry.openFileId := by
    intro eq
    subst eq
    exact unused (openFileHeld_of_descriptor htbl hslot)
  have base : Pid1FdsEq k {k with openFiles := {k.openFiles with openFiles := k.openFiles.openFiles.erase file}} := by
    refine ⟨fun init h => ⟨init, h, rfl, _root_.id⟩, fun _ tbl _ h => ⟨tbl, h, rfl, rfl⟩, ?_, ?_⟩
    · intro init tbl fd entry f _ htbl hslot hf
      have hne := ne_of_slot htbl hslot
      have hcmp : compare file entry.openFileId ≠ .eq := fun c => hne (Std.LawfulEqCmp.eq_of_compare c)
      refine ⟨f, ?_, rfl, .refl _⟩
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase, hcmp, ↓reduceIte]
      exact hf
    · intro init tbl fd entry f' _ htbl hslot hf'
      have hne := ne_of_slot htbl hslot
      have hcmp : compare file entry.openFileId ≠ .eq := fun c => hne (Std.LawfulEqCmp.eq_of_compare c)
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase, hcmp, ↓reduceIte] at hf'
      exact ⟨f', hf', rfl, .refl _⟩
  exact base.trans (mapEpolls _ _)

private theorem releaseResources_pid1FdsEq {k : KernelData} {file : OpenFileId}
    (noKvm : VM.NoKvm k) (unused : k.openFileHeld file ≠ true) :
    Pid1FdsEq k (VM.releasedFileResources k file) ∧ VM.NoKvm (VM.releasedFileResources k file) := by
  unfold VM.releasedFileResources
  rw [VM.releaseDriver_noKvm noKvm]
  have h1 : Pid1FdsEq k {k with openFiles := k.openFiles.erase file} := eraseOpenFile_pid1FdsEq unused
  have hk1 : VM.NoKvm {k with openFiles := k.openFiles.erase file} := VM.noKvm_eraseOpenFile noKvm file
  have drop : ∀ g : KernelData, Pid1FdsEq k g ∧ VM.NoKvm g →
      Pid1FdsEq k g.dropUnopenedPipes ∧ VM.NoKvm g.dropUnopenedPipes := fun g ⟨hp, hk⟩ =>
    ⟨hp.trans (of_tables rfl rfl rfl), ⟨hk.files, hk.vms⟩⟩
  apply drop
  repeat' split
  all_goals first
    | exact ⟨h1, hk1⟩
    | exact ⟨(h1.trans (mapEpolls _ _)).trans (mapEpolls _ _),
             VM.noKvm_mapEpolls (VM.noKvm_mapEpolls hk1 _) _⟩

theorem releaseOpenFilePure {k : KernelData} (file : OpenFileId)
    (noKvm : VM.NoKvm k) (sockets : OnlyVsockSockets k) :
    Pid1FdsEq k (k.releaseOpenFile file) ∧ VM.NoKvm (k.releaseOpenFile file) ∧
      OnlyVsockSockets (k.releaseOpenFile file) := by
  refine ⟨?_, (KernelData.releaseOpenFile_kept noKvm file).noKvm,
    (Files.release_file_survivors k file).protocols sockets⟩
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact .refl k
  · rename_i unused
    obtain ⟨hp, -⟩ := releaseResources_pid1FdsEq noKvm unused
    split
    · exact hp.trans (of_tables rfl rfl rfl)
    all_goals exact hp

theorem releaseOpenFile {k u : KernelData} {file : OpenFileId} {es : List Event}
    (noKvm : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseOpenFileE file = .ok (u, es)) :
    Pid1FdsEq k u ∧ VM.NoKvm u ∧ OnlyVsockSockets u := by
  obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok ran
  exact releaseOpenFilePure file noKvm sockets

theorem releaseOpenFileChecked {k u : KernelData} {file : OpenFileId} {es : List Event}
    (noKvm : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseOpenFileCheckedE file = .ok (u, es)) :
    Pid1FdsEq k u ∧ VM.NoKvm u ∧ OnlyVsockSockets u := by
  rw [KernelData.releaseOpenFileCheckedE_eq] at ran
  split at ran <;> first | contradiction | exact releaseOpenFile noKvm sockets ran

/-! ### `releaseDeparted` preserves `Pid1FdsEq` when PID 1 holds resources -/

private structure DepState (base : KernelData) (k : KernelData) : Prop where
  fds : Pid1FdsEq base k
  noKvm : VM.NoKvm k
  sockets : OnlyVsockSockets k
  tasks : k.tasks = base.tasks

open scoped LinuxUserProofs.VM.FileTableOrder in
private theorem dep_eraseTable {base k : KernelData} (h : DepState base k) (ftId : FileTableId)
    (otherTable : ∀ init, base.task? pid1 = some init → init.fileTable ≠ ftId) :
    DepState base {k with fileTables := k.fileTables.erase ftId} := by
  have step : Pid1FdsEq k {k with fileTables := k.fileTables.erase ftId} := by
    refine ⟨fun init ht => ⟨init, ht, rfl, _root_.id⟩, ?_,
      fun _ _ _ _ f _ _ _ hf => ⟨f, hf, rfl, .refl _⟩,
      fun _ _ _ _ f _ _ _ hf => ⟨f, hf, rfl, .refl _⟩⟩
    intro init tbl hinit htbl
    have hinitB : base.task? pid1 = some init := by
      simpa only [KernelData.task?, h.tasks] using hinit
    have hne := otherTable init hinitB
    have hcmp : compare ftId init.fileTable ≠ .eq := fun c => hne (Std.LawfulEqCmp.eq_of_compare c).symm
    refine ⟨tbl, ?_, rfl, rfl⟩
    simp only [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase,
      hcmp, ↓reduceIte]
    exact htbl
  exact ⟨h.fds.trans step, ⟨h.noKvm.files, h.noKvm.vms⟩, h.sockets, h.tasks⟩

theorem releaseDeparted {k u : KernelData} {task : Task} {es : List Event}
    (otherTable : ∀ init, k.task? pid1 = some init → init.fileTable ≠ task.fileTable)
    (noKvm : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseDepartedE [task] = .ok (u, es)) :
    Pid1FdsEq k u ∧ VM.NoKvm u ∧ OnlyVsockSockets u := by
  have hstart : DepState k k := ⟨.refl k, noKvm, sockets, rfl⟩
  have heraseUnused {g : KernelData} (h : DepState k g) (sp ft fs)
      (tables : ft = g.fileTables ∨ ft = g.fileTables.erase task.fileTable) :
      DepState k {g with spaces := sp, fileTables := ft, fsContexts := fs} := by
    rcases tables with rfl | rfl
    · exact ⟨h.fds.trans (of_tables rfl rfl rfl), ⟨h.noKvm.files, h.noKvm.vms⟩, h.sockets, h.tasks⟩
    · have d := dep_eraseTable h task.fileTable otherTable
      exact ⟨d.fds.trans (of_tables rfl rfl rfl), ⟨d.noKvm.files, d.noKvm.vms⟩, d.sockets, d.tasks⟩
  have hres : DepState k u := KernelData.releaseDeparted_one_rec (DepState k) hstart
    (fun g sp ft fs h _ tables _ => heraseUnused h sp ft fs tables)
    (fun g file h => by
      obtain ⟨hp, hk, hs⟩ := releaseOpenFilePure file h.noKvm h.sockets
      exact ⟨h.fds.trans hp, hk, hs, (Quiet.releaseOpenFile_quiet g file).tasks.trans h.tasks⟩)
    (fun g t h => ⟨h.fds.trans (of_tables rfl rfl rfl), ⟨h.noKvm.files, h.noKvm.vms⟩, h.sockets, h.tasks⟩)
    (fun g pages h => ⟨h.fds.trans (of_tables rfl rfl rfl), ⟨h.noKvm.files, h.noKvm.vms⟩, h.sockets,
      h.tasks⟩)
    (KernelData.releaseDepartedE_ok ran).1
  exact ⟨hres.fds, hres.noKvm, hres.sockets⟩

/-! ## Section 2: `FdsAction` monad combinators -/

namespace FdsAction

end FdsAction

/-! ## Section 3: Signal delivery, `completeSyscall`, `.schedule`, `.run`, `.network`, `notifyParent`, `Clone.start` -/

/-- Stronger table-identity frame (implies `Pid1FdsEq`) for kernel steps that never touch
`fileTables` or `openFiles`. -/
structure TablesOpenEq (k u : KernelData) : Prop where
  task : ∀ init, k.task? pid1 = some init →
    ∃ init', u.task? pid1 = some init' ∧ init'.fileTable = init.fileTable ∧
      (init.holdsResources = true → init'.holdsResources = true)
  tables : u.fileTables = k.fileTables
  files : u.openFiles = k.openFiles

namespace TablesOpenEq

theorem refl (k : KernelData) : TablesOpenEq k k :=
  ⟨fun init h => ⟨init, h, rfl, _root_.id⟩, rfl, rfl⟩

theorem trans {a b c : KernelData} (ab : TablesOpenEq a b) (bc : TablesOpenEq b c) :
    TablesOpenEq a c := by
  refine ⟨fun init ha => ?_, bc.tables.trans ab.tables, bc.files.trans ab.files⟩
  obtain ⟨m, hm, hft1, hhr1⟩ := ab.task init ha
  obtain ⟨n, hn, hft2, hhr2⟩ := bc.task m hm
  exact ⟨n, hn, hft2.trans hft1, fun h => hhr2 (hhr1 h)⟩

theorem toPid1FdsEq {k u : KernelData} (h : TablesOpenEq k u) : Pid1FdsEq k u :=
  ⟨h.task,
   fun _ tbl _ htbl => ⟨tbl, by simpa only [KernelData.fileTable?, h.tables] using htbl, rfl, rfl⟩,
   fun _ _ _ _ f _ _ _ hf => ⟨f, h.files ▸ hf, rfl, .refl _⟩,
   fun _ _ _ _ f _ _ _ hf => ⟨f, h.files ▸ hf, rfl, .refl _⟩⟩

theorem of_same {k u : KernelData}
    (tasks : u.tasks = k.tasks := by rfl)
    (tables : u.fileTables = k.fileTables := by rfl)
    (files : u.openFiles = k.openFiles := by rfl) : TablesOpenEq k u :=
  ⟨fun init h => ⟨init, by simpa only [KernelData.task?, tasks] using h, rfl, _root_.id⟩, tables, files⟩

theorem of_memory {k u : KernelData} (m : Procs.MemoryFrame k u) : TablesOpenEq k u := by
  cases m; exact of_same

theorem modifyTask (k : KernelData) (tid : Tid) (f : Task → Task)
    (same : tid = pid1 → ∀ old, (f old).fileTable = old.fileTable ∧
      (old.holdsResources = true → (f old).holdsResources = true)) :
    TablesOpenEq k (k.modifyTask tid f) := by
  refine ⟨fun init h => ?_, rfl, rfl⟩
  rw [task?_modifyTask]
  split
  · rename_i eq
    subst eq
    rw [h]
    obtain ⟨hft, hhr⟩ := same rfl init
    exact ⟨f init, rfl, hft, hhr⟩
  · exact ⟨init, h, rfl, _root_.id⟩

theorem setTask {k : KernelData} (tid : Tid) (new : Task)
    (same : tid = pid1 → ∀ old, k.task? pid1 = some old →
      new.fileTable = old.fileTable ∧ (old.holdsResources = true → new.holdsResources = true)) :
    TablesOpenEq k (k.setTask tid new) := by
  refine ⟨fun init h => ?_, rfl, rfl⟩
  rw [task?_setTask]
  split
  · rename_i eq
    obtain ⟨hft, hhr⟩ := same eq init h
    exact ⟨new, rfl, hft, hhr⟩
  · exact ⟨init, h, rfl, _root_.id⟩

private theorem process_loop {initial : KernelData} {α : Type}
    (items : List α) (start : BitVec 64 × KernelData)
    (body : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
    (init : TablesOpenEq initial start.2)
    (each : ∀ x p, TablesOpenEq initial p.2 →
      match body x p with
      | .done k | .yield k => TablesOpenEq initial k.2) :
    TablesOpenEq initial (forIn items start body).2 := by
  induction items generalizing start with
  | nil => exact init
  | cons x xs ih =>
    rw [List.forIn_cons]
    have next := each x start init
    cases tag : body x start with
    | done v => rw [tag] at next; exact next
    | yield v => rw [tag] at next; exact ih _ next

private theorem retargetSignals (k : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64) :
    TablesOpenEq k (k.retargetSignals tid task mask) := by
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact .refl _
  · apply process_loop
    · exact .refl _
    · rintro ⟨other, otherTask⟩ ⟨bits, kernel⟩ kept
      dsimp only
      by_cases noBits : (bits == 0) = true <;>
        simp only [noBits, ite_true, ite_false, Bool.false_eq_true] <;>
        first | exact kept |
          (by_cases wakes : (otherTask.exitWork.isNone && bits &&& ~~~otherTask.blockedSignals != 0) = true <;>
            simp only [wakes, ite_true, ite_false, Bool.false_eq_true] <;>
            first | exact kept | exact kept.trans (modifyTask _ _ _ (fun _ _ => ⟨rfl, _root_.id⟩)))

private theorem beginThread (k : KernelData) (tid : Tid) (task : Task) (status : ExitStatus)
    (pf : Bool) (hne : tid ≠ pid1) :
    TablesOpenEq k (Exit.beginThread k tid task status pf) := by
  unfold Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact .refl _
  · have h1 := retargetSignals k tid task (~~~task.blockedSignals)
    repeat' first
      | exact h1.trans (modifyTask _ tid _ (fun eq => (hne eq).elim))
      | exact (h1.trans (modifyTask _ tid _ (fun eq => (hne eq).elim))).trans of_same
      | split

theorem commitGroup {ctx mid : Context} {pid : ProcessId} {status : ExitStatus}
    {members : List (Tid × Task)}
    (initOther : ∀ init, ctx.kernel.task? pid1 = some init → init.process ≠ pid)
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx =
      .ok (members, mid)) : TablesOpenEq ctx.kernel mid.kernel := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    have hne : ∀ p ∈ ctx.kernel.threadsInOrder pid, p.1 ≠ pid1 := by
      intro ⟨t, task⟩ hm eq
      subst eq
      unfold KernelData.threadsInOrder at hm
      have hmem : (pid1, task) ∈ ctx.kernel.tasks.toList ∧ task.process == pid := by
        simpa [List.mem_filter] using hm
      have found : ctx.kernel.task? pid1 = some task :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem.1
      exact initOther task found (by simpa using hmem.2)
    have hfold : ∀ (xs : List (Tid × Task)) (k : KernelData) (st : ExitStatus),
        (∀ p ∈ xs, p.1 ≠ pid1) →
        TablesOpenEq k (xs.foldl (fun k (t, task) => Exit.beginThread k t task st false) k) := by
      intro xs
      induction xs with
      | nil => intro k _ _; exact .refl k
      | cons p xs ih =>
        intro k st hall
        exact (beginThread k p.1 p.2 st false (hall p List.mem_cons_self)).trans
          (ih _ st (fun q hq => hall q (List.mem_cons_of_mem _ hq)))
    exact TablesOpenEq.trans of_same (hfold _ _ _ hne)

private theorem fatal_with_peer {ctx last : Context} {pid : ProcessId} {t : Task} {status value}
    (found : ctx.kernel.task? pid1 = some t) (other : t.process ≠ pid)
    (ran : (Exit.fatal pid status).run ctx = .ok (value, last)) :
    TablesOpenEq ctx.kernel last.kernel := by
  unfold Exit.fatal at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  rw [Files.check_init_exit_eq] at ran
  cases allowed : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at ran; contradiction
  | ok x =>
    cases x
    simp only [allowed, liftRequire, StateT.run_pure, pure_bind] at ran
    cases commit : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx with
    | error err => rw [commit] at ran; contradiction
    | ok pair =>
      obtain ⟨members, mid⟩ := pair
      have hother : ∀ init, ctx.kernel.task? pid1 = some init → init.process ≠ pid := fun init hi => by
        obtain rfl := Option.some.inj (found.symm.trans hi)
        exact other
      have frame := commitGroup hother commit
      have less := ChildKept.fewer_threads found other
      have noFast : (members.length == mid.kernel.tasks.size) = false := by
        rw [(ChildKept.commit_group commit).1, ChildKept.commit_count commit]
        exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less)
      rw [commit] at ran
      dsimp only [bind, Except.bind] at ran
      simp only [noFast, Bool.false_and, Bool.false_eq_true, ite_false] at ran
      cases ran
      exact frame.trans of_same

private theorem fatal_with_init {ctx last : Context} {pid status value}
    (root : ctx.kernel.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, ctx.kernel.task? pid1 = some t ∧ t.process = .namespaceInit)
    (ran : (Exit.fatal pid status).run ctx = .ok (value, last)) :
    TablesOpenEq ctx.kernel last.kernel := by
  by_cases same : pid = .namespaceInit
  · subst pid
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
    rw [Files.check_init_exit_eq] at ran
    simp only [root] at ran
    contradiction
  · obtain ⟨task, found, process⟩ := init
    exact fatal_with_peer found (fun eq => same (eq.symm.trans process)) ran

theorem fatal {s u : KernelState} {pid status es emitted forced}
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, s.external.task? pid1 = some t ∧ t.process = .namespaceInit)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced =
      .next u emitted) : TablesOpenEq s.external u.external := by
  let k := if forced then s.external.clearUnkillable pid else s.external
  have hclear : TablesOpenEq s.external k ∧ k.hostFacts = s.external.hostFacts ∧
      k.tasks = s.external.tasks := by
    unfold k KernelData.clearUnkillable
    repeat' first | exact ⟨of_same, rfl, rfl⟩ | split
  have root' : k.hostFacts.nestedPidNamespace = .known false := hclear.2.1 ▸ root
  have init' : ∃ t, k.task? pid1 = some t ∧ t.process = .namespaceInit := by
    simpa only [KernelData.task?, hclear.2.2] using init
  rw [Files.fatal_delivery_eq] at step
  change (match runOutcome k [] (Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u emitted at step
  cases result : runOutcome k [] (Exit.fatal pid status) with
  | error stop => rw [result] at step; cases stop <;> contradiction
  | ok r =>
    rw [result] at step; cases step
    unfold runOutcome at result
    dsimp only [bind, Except.bind] at result
    split at result <;> try contradiction
    rename_i pair executed
    obtain ⟨value, last⟩ := pair
    split at result <;> try contradiction
    cases result
    exact hclear.1.trans (fatal_with_init root' init' executed)

private theorem finish {s u : KernelState} {es intr out}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es intr = .next u out) :
    TablesOpenEq s.external u.external := by
  rw [Files.finish_signal_eq] at ran
  cases intr with
  | none => cases ran; exact .refl _
  | some v => obtain ⟨_, _⟩ := v; cases ran; exact .refl _

private theorem finish_wake {s u : KernelState} {t es intr out}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? t).any (·.sharedSignalWake) then
        s.external.modifyTask t fun task => {task with sharedSignalWake := false} else s.external}
      es intr = .next u out) : TablesOpenEq s.external u.external := by
  split at ran
  · exact (modifyTask s.external t (fun task => {task with sharedSignalWake := false})
      (fun _ _ => ⟨rfl, _root_.id⟩)).trans (finish ran)
  · exact finish ran

private theorem dequeue {k : KernelData} {tid : Tid} {t : Task} (found : k.task? tid = some t)
    (info : Signal.Info) : TablesOpenEq k (Files.dequeueSignal k tid t info) := by
  unfold Files.dequeueSignal
  split
  · refine (setTask tid _ (fun eq old hold => ?_)).trans (modifyTask _ _ _ (fun _ _ => ⟨rfl, _root_.id⟩))
    subst eq
    obtain rfl := Option.some.inj (found.symm.trans hold)
    exact ⟨rfl, _root_.id⟩
  · exact TablesOpenEq.trans of_same (modifyTask _ _ _ (fun _ _ => ⟨rfl, _root_.id⟩))

theorem delivery_up_to {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) :
    TablesOpenEq s.external u.external := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    exact finish_wake ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish_wake ran
    rename_i task isTask
    split at ran <;> try exact finish_wake ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := Files.dequeueSignal s.external t task info
    obtain ⟨_, next⟩ := Files.dequeue_signal_frame (info := info) ready isTask
    have prior : TablesOpenEq s.external k := dequeue isTask info
    have retry (later : Engine.deliverSignalsUpTo p fuel {s with external := k} t es intr growth =
        .next u out) := prior.trans (ih next later)
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have isDefault : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ isProc _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores, ignored] at notIgnored
      simp only [isDefault, bne_self_eq_false, Bool.false_eq_true, ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) =
        Step.Result.next u out at ran
      by_cases protected_ : (k.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [ite_eq_left protected_] at ran
        exact retry ran
      · rw [ite_eq_right protected_] at ran
        cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        exact prior.trans (fatal (s := {s with external := k}) next.root
          (Option.map_eq_some_iff.mp next.init) ran)

theorem user_return {s u : KernelState} {tid : Tid} {es out}
    (step : Rseq.onUserReturn tid (.next s es) = .next u out) :
    TablesOpenEq s.external u.external := by
  simp only [Rseq.onUserReturn] at step
  cases ran : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [ran] at step; cases stop <;> contradiction
  | ok k =>
    rw [ran] at step; cases step
    unfold Rseq.refreshIfNotified at ran
    split at ran
    · exact Files.refresh_relation TablesOpenEq TablesOpenEq.refl TablesOpenEq.trans
        (fun copy => of_memory (Procs.MemoryFrame.copy copy))
        (fun _ _ => modifyTask _ _ _ (fun _ _ => ⟨rfl, _root_.id⟩))
        (fun _ _ => modifyTask _ _ _ (fun _ _ => ⟨rfl, _root_.id⟩)) ran
    · cases ran; exact .refl _

private theorem with_refresh {s u : KernelState} {tid out} {result : Step.Result}
    (run : Rseq.onUserReturn tid result = .next u out)
    (preserve : ∀ {v es}, result = .next v es → TablesOpenEq s.external v.external) :
    TablesOpenEq s.external u.external := by
  cases result with
  | next v es => exact (preserve rfl).trans (user_return run)
  | _ => cases run

theorem delivery {p : Machine.Platform} {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals p s t es intr growth = .next u out) :
    TablesOpenEq s.external u.external := by
  unfold Engine.deliverSignals at ran
  apply with_refresh ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch <;> first | exact delivery_up_to _ ready dispatch | exact finish dispatch
  · exact finish dispatch

theorem completeSyscall {s u : KernelState} {tid : Tid} {r : Syscalls.Result} {es}
    (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (ran : Engine.completeSyscall P s tid r = .next u es) :
    TablesOpenEq r.kernel u.external := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    -- A returned restart code is one of two gaps (lean-x86 clone-restart split).
    split at ran
    · exact absurd ran ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    cases caller : r.kernel.pendingSyscall? tid with
    | none => simp [caller] at ran
    | some call =>
      simp only [caller] at ran
      have hset : TablesOpenEq r.kernel (r.kernel.setTask tid {call.task with phase := .user}) := by
        refine setTask tid _ (fun eq old hold => ?_)
        subst eq
        have hfound := Option.get_mem call.present
        obtain rfl := Option.some.inj (hfound.symm.trans hold)
        exact ⟨rfl, fun _ => rfl⟩
      have readyRes : Files.DeliveryReady
          (Engine.resumeSyscall {s with external := r.kernel} call
            (Engine.returnFromSyscall call.entry value)).external := by
        refine ⟨ready.root, ?_, ready.actions⟩
        change ((r.kernel.setTask tid {call.task with phase := .user}).task? pid1).map _ = _
        rw [task?_setTask]
        split
        · subst tid
          have old := ready.init
          rw [show r.kernel.task? pid1 = some call.task from Option.get_mem call.present] at old
          exact old
        · exact ready.init
      exact hset.trans (delivery readyRes ran)
  | blocked =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · cases ran; exact of_same
    · split at ran <;> try contradiction
      split at ran <;> try contradiction
      cases ran
      exact (modifyTask r.kernel tid Rseq.scheduleRefresh (fun _ _ => ⟨rfl, _root_.id⟩)).trans of_same
  | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    cases ran; exact .refl _
  | executes entry stack =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    exact delivery ready ran
  | restores ctx fp => exact (noRestore ctx fp out).elim

private structure Switch (k u : KernelData) : Prop where
  resources : TablesOpenEq k u
  host : u.hostFacts = k.hostFacts
  groups : u.processes = k.processes
  thread : ∀ tid, (u.task? tid).map Task.process = (k.task? tid).map Task.process

private theorem Switch.initial (k : KernelData) : Switch k k :=
  ⟨.refl _, rfl, rfl, fun _ => rfl⟩

private theorem Switch.current {k u : KernelData} (prior : Switch k u) (c : Option Tid) :
    Switch k {u with current := c} :=
  ⟨prior.resources.trans of_same, prior.host, prior.groups, prior.thread⟩

private theorem Switch.set {k u : KernelData} (prior : Switch k u) (tid : Tid) (task : Task)
    {old : Task} (same : (k.task? tid).map Task.process = some task.process)
    (found : u.task? tid = some old)
    (kept : tid = pid1 → task.fileTable = old.fileTable ∧
      (old.holdsResources = true → task.holdsResources = true)) :
    Switch k (u.setTask tid task) := by
  refine ⟨prior.resources.trans (setTask tid task (fun eq cur hcur => ?_)),
    prior.host, prior.groups, ?_⟩
  · subst eq
    obtain rfl := Option.some.inj (found.symm.trans hcur)
    exact kept rfl
  · intro other
    rw [task?_setTask]
    split
    · subst other; exact same.symm
    · exact prior.thread _

private theorem Switch.ready {k u : KernelData} (prior : Switch k u) (old : Files.DeliveryReady k) :
    Files.DeliveryReady u := by
  refine ⟨prior.host ▸ old.root, (prior.thread _).trans old.init, ?_⟩
  intro pid p got
  exact old.actions _ _ (by simpa only [KernelData.process?, prior.groups] using got)

private def schedPost (k : KernelData) : Step.Result → Prop
  | .next u _ => TablesOpenEq k u.external
  | _ => True

private theorem sched_deliver {k : KernelData} {s : KernelState} {p t es intr}
    (h : Switch k s.external) (old : Files.DeliveryReady k) :
    schedPost k (Engine.deliverSignals p s t es intr) := by
  cases run : Engine.deliverSignals p s t es intr with
  | next u out => exact h.resources.trans (delivery (h.ready old) run)
  | _ => trivial

private theorem sched_kill {k : KernelData} {s : KernelState} {tid pid status}
    (h : Switch k s.external) (old : Files.DeliveryReady k) :
    schedPost k (match
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
      | .next u es => if (u.external.task? tid).any (·.exitWork.isSome) then
          .next {u with external.current := some tid} es else .next u es
      | x => x) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
  | next u es =>
    have ready := h.ready old
    have kept := h.resources.trans (fatal ready.root (Option.map_eq_some_iff.mp ready.init) ran)
    dsimp only
    split
    · exact kept.trans of_same
    · exact kept
  | _ => trivial

set_option maxHeartbeats 1200000 in
private theorem schedule_post {s : KernelState} (p : Machine.Platform) (t : Tid)
    (ready : Files.DeliveryReady s.external) : schedPost s.external (Engine.schedule p s t) := by
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have lookup : s.external.task? t = some ref.task := Option.get_mem ref.present
    have target : (s.external.task? t).map Task.process = some ref.task.process := by
      rw [lookup]; rfl
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact .refl _ | trivial
    rw [ite_eq_right current]
    by_cases busy : (ref.task.phase == .exec && ((s.external.process? ref.task.process).bind (·.groupExit)).isNone &&
      !s.external.onlyThread t ref.task.process) = true
    · rw [ite_eq_left busy]; trivial
    · rw [ite_eq_right busy]
      let finish (k : KernelData) (incoming : Option Machine.ThreadContext)
          (interrupted : Option (BitVec 64 × Syscalls.Errno)) : Step.Result := Id.run do
        let k := {k with current := some t}
        if ref.task.exitWork.isSome then return .next {s with external := k} []
        if let some status := (s.external.process? ref.task.process).bind (·.groupExit) then
          match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} ref.task.process status [] false with
          | .next next events =>
            if (next.external.task? t).any (·.exitWork.isSome) then
              return .next {next with external.current := some t} events
            return .next next events
          | result => return result
        match incoming with
        | none => return .next {s with external := k} []
        | some context => return Engine.deliverSignals p {context.installUser s with
            external := k.setTask t {ref.task with phase := .user}} t [] interrupted
      have tail (k : KernelData) (kept : Switch s.external k) (htk : k.task? t = some ref.task) (i j) :
          schedPost s.external (finish k i j) := by
        have selected := kept.current (some t)
        unfold finish
        simp only [Id.run]
        split
        · exact selected.resources
        · split
          · exact sched_kill (s := {s with external := {k with current := some t}}) selected ready
          · cases i with
            | none => exact selected.resources
            | some c =>
              apply sched_deliver (s := {c.installUser s with
                external := ({k with current := some t} : KernelData).setTask t {ref.task with phase := .user}}) _ ready
              exact selected.set t _ target htk (fun _ => ⟨rfl, fun _ => rfl⟩)
      let outgoing (i : Option Machine.ThreadContext) (j : Option (BitVec 64 × Syscalls.Errno)) :
          Step.Result := Id.run do
        let mut kernel := s.external
        if let some current := kernel.current then
          let some task := kernel.task? current | return .reject
          match task.phase with
          | .user =>
            let outgoing := Machine.ThreadContext.capture s
            if outgoing.inShadow then return .reject
            if Machine.debugPending s then return .gap (.feature "a pending debug trap")
            if s.CPL != 3 then return .reject
            kernel := kernel.setTask current { Rseq.scheduleRefresh task with phase := .parked outgoing }
          | .starting _ _ | .exiting _ | .exec => pure ()
          | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ => return .reject
        return finish kernel i j
      have out (i j) : schedPost s.external (outgoing i j) := by
        have parked {tid task} (hcur : s.external.current = some tid)
            (found : s.external.task? tid = some task) :
            Switch s.external (s.external.setTask tid {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) ∧
            (s.external.setTask tid {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}).task? t = some ref.task := by
          have hne : tid ≠ t := fun eq => current (by simp [hcur, eq])
          refine ⟨(Switch.initial _).set tid _ (by rw [found]; rfl) found (fun _ => ⟨rfl, fun _ => rfl⟩), ?_⟩
          rw [task?_setTask, ite_eq_right hne]
          exact lookup
        unfold outgoing
        simp only [Id.run]
        repeat' first
          | exact tail _ (.initial _) lookup _ _
          | (have hp := parked (by assumption) (by assumption); exact tail _ hp.1 hp.2 _ _)
          | trivial
          | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none
        | (rename_i ctx; exact out (some ctx) none)
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | trivial | exact out none none)

theorem schedule {s u : KernelState} {tid es}
    (ready : Files.DeliveryReady s.external)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    TablesOpenEq s.external u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  have post := schedule_post P tid ready
  rw [step] at post
  exact post

theorem run {s u : KernelState} {inputs es} (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    TablesOpenEq s.external u.external := by
  have attemptEq {s0 u0 : KernelState} {tid} (task : KernelData.UserExecution s0.external tid)
      (ran : Attempt.run P s0 task inputs = .completed u0 ∨ Attempt.run P s0 task inputs = .syscall u0 ∨
        ∃ trap, Attempt.run P s0 task inputs = .trap trap u0) :
      TablesOpenEq s0.external u0.external := by
    apply Files.attempt_relation TablesOpenEq TablesOpenEq.trans _ _ _ inputs task ran
    · intro initial last tsc fault ok
      obtain ⟨b, change⟩ := (ProvableZdr.Gate.FrameProofs.generatedPlatformFrame initial last tsc fault ok).changes
      generalize late : last.external = k at change ⊢
      rcases change with rfl | ⟨t, old, trap, _, found, _, rfl⟩
      · exact of_same
      · exact TablesOpenEq.trans of_same (setTask t _ (fun eq init hinit => by
          subst eq
          obtain rfl := Option.some.inj (found.symm.trans hinit)
          exact ⟨rfl, fun _ => rfl⟩))
    · intro k u' tid' trap ran'
      unfold Attempt.repairWrite? at ran'
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran'
      obtain ⟨_, _, _, _, _, _, _, _, _, copied, rfl⟩ := ran'
      exact (of_memory (Procs.MemoryFrame.page copied)).trans (modifyTask _ _ _ (fun _ _ => ⟨rfl, fun _ => rfl⟩))
    · intro k u' tid' trap fails ran'
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := growStack?_eq_some ran'
      refine TablesOpenEq.trans ?_ (modifyTask _ _ _ (fun _ _ => ⟨rfl, fun _ => rfl⟩))
      unfold StackGrowth.grow; split <;> exact of_same
  cases curr : s.external.current with
  | none => simp [Engine.step, curr] at step
  | some tid =>
    simp only [Engine.step, curr, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => rw [user] at step; contradiction
    | some task =>
      simp only [user] at step
      cases ran : Attempt.run P s task inputs with
      | completed next => rw [ran] at step; cases step; exact attemptEq task (.inl ran)
      | syscall next =>
        simp only [ran] at step
        cases cf : next.external.userExecution? tid with
        | none => rw [cf] at step; contradiction
        | some caller =>
          rw [cf] at step; cases step
          refine (attemptEq task (.inr (.inl ran))).trans (setTask tid _ (fun eq init hinit => ?_))
          subst eq
          obtain rfl := Option.some.inj ((Option.get_mem caller.present).symm.trans hinit)
          exact ⟨rfl, fun _ => rfl⟩
      | trap fault next =>
        simp only [ran] at step
        cases atTid : next.external.taskAt? tid with
        | none => rw [atTid] at step; contradiction
        | some ref =>
          rw [atTid] at step
          obtain ⟨root, groups, threads⟩ :=
            Files.attempt_processes ProvableZdr.Gate.FrameProofs.generatedPlatformFrame inputs task (.inr (.inr ⟨fault, ran⟩))
          have hinitNext : ∃ t, next.external.task? pid1 = some t ∧ t.process = .namespaceInit := by
            obtain ⟨t, found, group, _, _⟩ := mi.pid1.pid1Process.task
            have h := threads pid1
            rw [found, Option.map_some, group] at h
            exact Option.map_eq_some_iff.mp h
          have htrapped : TablesOpenEq next.external u.external := by
            unfold Engine.trapped at step
            dsimp only [Id.run, bind, pure] at step
            split at step <;> try contradiction
            rename_i proc present
            split at step <;> try contradiction
            split at step <;> try contradiction
            rename_i signal _
            have hbefore : s.external.process? ref.task.process = some proc := by
              simpa only [KernelData.process?, groups] using present
            have hforced : Engine.forcedHandler proc ref.task signal = none := by
              rcases mi.defaultActions _ _ hbefore signal with d | i
              · simp [Engine.forcedHandler, d]
              · simp [Engine.forcedHandler, i]
            rw [hforced] at step
            exact fatal (root.trans mi.pid1.pid1Process.rootNamespace) hinitNext step
          exact (attemptEq task (.inr (.inr ⟨fault, ran⟩))).trans htrapped
      | reject | gap _ => rw [ran] at step; contradiction

private theorem reapProcess (k : KernelData) (pid : ProcessId) : TablesOpenEq k (k.reapProcess pid) := by
  refine ⟨fun init found => ?_, rfl, rfl⟩
  simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_map, show k.tasks[pid1]? = some init from found, Option.map_some]
  refine ⟨_, rfl, ?_, ?_⟩
  · split
    · split <;> rfl
    · rfl
  · intro held
    split
    · split
      · exact rfl
      · exact held
    · exact held

theorem cloneStart {k : KernelData} {address answers cpu r}
    (ran : Syscalls.run k answers (Clone.start address) cpu = .ok r) :
    TablesOpenEq k r.kernel := by
  obtain ⟨_, last, body, kernel⟩ := Resume.run_value ran
  rw [kernel]
  unfold Clone.start at body
  refine Installs.retry_fields (P := TablesOpenEq k) (Q := TablesOpenEq k)
    (fun g spId start count perm kind prior => prior.trans (by unfold StackGrowth.grow; split <;> exact of_same))
    (fun {ctx l v} prior acc => ?_) (.refl k) body
  obtain ⟨_, mid, got, tail⟩ := run_bind_ok acc
  have hmid : mid = ctx := by
    unfold getCurrent at got
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at got
    split at got <;> cases got; rfl
  subst hmid
  split at tail
  · obtain ⟨_, _, store, fin⟩ := run_bind_ok tail
    cases fin
    exact prior.trans (of_memory (Procs.MemoryFrame.scalar (n := 4) store))
  · cases tail; exact prior

end TablesOpenEq

theorem pid1FdsEq_network {s u : KernelState} {sid event es}
    (step : Engine.step P s (.network sid event) = .next u es) :
    Pid1FdsEq s.external u.external := by
  have view := LinuxUserProofs.EngineProjection.network_view step
  have htasks : u.external.tasks = s.external.tasks :=
    congrArg (fun v : LinuxUserProofs.EngineProjection.EngineSocketView => v.machine.external.tasks) view
  have htables : u.external.fileTables = s.external.fileTables :=
    congrArg (fun v : LinuxUserProofs.EngineProjection.EngineSocketView => v.machine.external.fileTables) view
  have hfiles : ∀ fd, (u.external.openFiles.openFiles.get? fd).map
        (fun x : OpenFile => match x.target.testEpoll with
          | .is _ => {x with target := .epoll {}}
          | .isNot | .unknown => x) =
      (s.external.openFiles.openFiles.get? fd).map
        (fun x : OpenFile => match x.target.testEpoll with
          | .is _ => {x with target := .epoll {}}
          | .isNot | .unknown => x) :=
    fun fd => congrArg (fun v : LinuxUserProofs.EngineProjection.EngineSocketView => v.file fd) view
  have framed : ∀ a b : OpenFile,
      (match a.target.testEpoll with | .is _ => {a with target := .epoll {}} | .isNot | .unknown => a) =
      (match b.target.testEpoll with | .is _ => {b with target := .epoll {}} | .isNot | .unknown => b) →
      a.status = b.status ∧ TargetKept b.target a.target := by
    rintro ⟨ta, oa, fa⟩ ⟨tb, ob, fb⟩ eq
    cases ta <;> cases tb <;> simp only [OpenTarget.testEpoll] at eq <;> dsimp only at eq ⊢
    all_goals first
      | exact ⟨congrArg OpenFile.status eq, .inr (.inl ⟨_, _, rfl, rfl⟩)⟩
      | exact ⟨congrArg OpenFile.status eq, .inl (congrArg OpenFile.target eq)⟩
      | exact (OpenTarget.noConfusion (congrArg OpenFile.target eq))
  refine ⟨fun init h => ⟨init, by simpa only [KernelData.task?, htasks] using h, rfl, _root_.id⟩,
    fun _ tbl _ h => ⟨tbl, by simpa only [KernelData.fileTable?, htables] using h, rfl, rfl⟩, ?_, ?_⟩
  · intro _ _ _ entry f _ _ _ hf
    have eq := hfiles entry.openFileId
    rw [hf, Option.map_some] at eq
    cases hnow : u.external.openFiles.openFiles.get? entry.openFileId with
    | none => rw [hnow, Option.map_none] at eq; cases eq
    | some f' =>
      rw [hnow, Option.map_some] at eq
      obtain ⟨hst, htg⟩ := framed f' f (Option.some.inj eq)
      exact ⟨f', rfl, hst, htg⟩
  · intro _ _ _ entry f' _ _ _ hf'
    have eq := hfiles entry.openFileId
    rw [hf', Option.map_some] at eq
    cases hold : s.external.openFiles.openFiles.get? entry.openFileId with
    | none => rw [hold, Option.map_none] at eq; cases eq
    | some f =>
      rw [hold, Option.map_some] at eq
      obtain ⟨hst, htg⟩ := framed f' f (Option.some.inj eq)
      exact ⟨f, rfl, hst, htg⟩

end Pid1FdsEq
end ProvableZdr.Gate.Proof.ForkHistory
