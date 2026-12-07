import ProvableZdr.Llama2c.Musl.Stdio.OpenEvery
import ProvableZdr.Llama2c.Musl.Stdio.OpenFresh
import ProvableZdr.Llama2c.Musl.Stdio.Heap

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenLookup
open X86 LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

private theorem ftCompare (a b : FileTableId) : compare a b=compare a.val b.val := by
  cases a; cases b; simp [compare,instOrdFileTableId.ord]

local instance : Std.TransCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_swap := by intros; simp only [ftCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by intros; simp only [ftCompare] at *; exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

local instance : Std.LawfulEqCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_of_compare := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg FileTableId.mk ((Std.compare_eq_iff_eq).mp ((ftCompare _ _).symm.trans h))

def Available (k : KernelData) (fd : Nat) : Prop :=
  ∀ table, k.currentFileTable?=some table → table.descriptors.get? fd=none ∧
    ∀ i<fd, (table.descriptors.get? i).isSome=true

private theorem uniqueFd {tab : FileTable} {limit fd expected}
    (h : FileTable.LowestFree tab limit 0 fd) (free : tab.descriptors.get? expected=none)
    (prior : ∀ i<expected, (tab.descriptors.get? i).isSome=true) : fd=expected := by
  simp only [FileTable.LowestFree,FileTable.lowestFree,Bool.and_eq_true,Nat.zero_le,decide_true,Bool.true_and,
    List.all_eq_true,List.mem_range,Bool.or_eq_true, Nat.not_lt_zero,decide_false,Bool.false_eq_true,false_or] at h
  by_cases lt : fd<expected
  · have unused := h.1.2
    have used := prior fd lt
    rw [Option.isNone_iff_eq_none] at unused
    rw [unused] at used
    contradiction
  · by_cases gt : expected<fd
    · have occupied := h.2 expected gt
      rw [free] at occupied
      contradiction
    · exact Nat.le_antisymm (Nat.le_of_not_gt gt) (Nat.le_of_not_gt lt)

theorem installedTable {k : KernelData} {task : Task} {table : FileTable}
    (ht : k.currentTask?=some task) (tab : k.currentFileTable?=some table) (fd : Nat) (id : FileId) :
    (k.installOpenFile task.fileTable fd (releaseFile id) false).currentFileTable?=
      some (table.insert fd ⟨k.freshOpenFile,false⟩) := by
  let dst := k.installOpenFile task.fileTable fd (releaseFile id) false
  have task' : dst.currentTask?=some task := ht
  change dst.currentFileTable?=_
  simp only [KernelData.currentFileTable?,task',Option.bind_some]
  simp only [KernelData.currentFileTable?,ht,Option.bind_some,KernelData.fileTable?] at tab
  change (k.fileTables.modify task.fileTable _).get? task.fileTable=_
  rw [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify]
  simp only [Std.ReflCmp.compare_self,↓reduceIte,←Std.TreeMap.get?_eq_getElem?,tab,Option.map_some]

/-- Information needed across __fdopen's malloc: the new static-target descriptor
and every pre-existing descriptor, including fds 0, 1 and 2. -/
theorem descriptors {k file v dst fd} (reply : Reply k file v dst) (next : Available k fd) :
    Failed k v dst ∨
      (v=BitVec.ofNat 64 fd ∧ DescriptorIs dst fd (.file file) ∧
      (∀ old target, DescriptorIs k old target → DescriptorIs dst old target) ∧
      ∃ task, k.currentTask?=some task ∧ dst=k.installOpenFile task.fileTable fd (releaseFile file) false) := by
  obtain ⟨task,r,ht,tab,rid,err|⟨d,lowest,vword,rfl⟩⟩ := reply
  · exact .inl err
  · obtain ⟨missing,prior⟩ := next _ tab
    have eq : d=fd := uniqueFd lowest missing prior
    subst d
    rw [rid]
    have table' := installedTable ht tab fd file
    refine .inr ⟨vword,⟨_,⟨k.freshOpenFile,false⟩,releaseFile file,table',?_,?_,rfl⟩,?_,⟨task,ht,rfl⟩⟩
    · change (r.fileTable.descriptors.insert fd _).get? fd=_; simp
    · change (k.openFiles.openFiles.insert _ _).get? _=_; simp
    · intro old target found
      obtain ⟨oldTable,entry,description,selected,atFd,atId,kind⟩ := found
      cases tab.symm.trans selected
      have different : fd≠old := by rintro rfl; cases missing.symm.trans atFd
      have idNe : k.freshOpenFile≠entry.openFileId := by
        intro eq
        rw [←eq,freshDescription] at atId
        contradiction
      refine ⟨_,entry,description,table',?_,?_,kind⟩
      · change (r.fileTable.descriptors.insert fd _).get? old=_
        simpa [Std.TreeMap.getElem?_insert,different] using atFd
      · change (k.openFiles.openFiles.insert k.freshOpenFile _).get? entry.openFileId=_
        simpa [Std.TreeMap.getElem?_insert,idNe] using atId

theorem allocatedAcrossHeap {c m m' H'} (h : Mallocng.HeapFrame c m m' H') {fd file}
    (old : DescriptorIs m fd (.file file)) : DescriptorIs m' fd (.file file) :=
  FileHeap.descriptors h fd (.inl ⟨file,rfl⟩) old

end ProvableZdr.Llama2c.Musl.Stdio.OpenLookup
