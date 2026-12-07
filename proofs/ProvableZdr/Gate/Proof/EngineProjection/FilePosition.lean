import ProvableZdr.Gate.Proof.EngineProjection.SeekStops
import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialOrder

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Each open description of an inode has a representable signed file offset. -/
def Bounded (files : OpenFileTable) : Prop :=
  ∀ {id f inode}, files.openFiles.get? id = some f → f.target = .file inode → f.offset ≤ maxFileOffset

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : Bounded s.external.openFiles := by
  intro id f inode row _
  rw [boot_no_files loaded id] at row
  cases row

theorem insert {files : OpenFileTable} (old : Bounded files) (id : OpenFileId) (f : OpenFile)
    (bound : ∀ inode, f.target = .file inode → f.offset ≤ maxFileOffset) : Bounded (files.insert id f) := by
  intro key g inode row target
  simp only [OpenFileTable.insert,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert] at row
  split at row
  · cases row; exact bound _ target
  · exact old row target

theorem setOffset {k : KernelData} (old : Bounded k.openFiles) (id : OpenFileId) (f : OpenFile)
    {n : Nat} (bound : n ≤ maxFileOffset) : Bounded (k.setOpenFileOffset id f n).openFiles :=
  insert old id {f with offset := n} (fun _ _ => bound)

theorem epolls {files : OpenFileTable} (old : Bounded files) (g : Epoll.State → Epoll.State) :
    Bounded (files.mapEpolls g) := by
  intro id f inode row target
  simp only [OpenFileTable.mapEpolls,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map] at row
  obtain ⟨prior,atPrior,eq⟩ := Option.map_eq_some_iff.mp row
  split at eq
  · subst f; cases target
  · subst f; exact old atPrior target
  · subst f; exact old atPrior target

/-- The kernel's signed-offset check keeps the offset within the filesystem's maximum. -/
theorem checkedBound {maximum base n : Nat} {shifted : Int} (result : Lseek.checkedOffset maximum base shifted = some n) :
    n ≤ maximum := by
  simp only [Lseek.checkedOffset] at result
  split at result
  · cases result
  · rename_i valid
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Int.not_lt] at valid
    cases result
    exact Int.toNat_le.mpr valid.2

/-- In lean-x86, `Lseek.checkedOffset` checks against `maximum` alone (no longer
`min maximum maxFileOffset`), so the offset stays signed only under a maximum that does. -/
theorem checked {maximum base n : Nat} {shifted : Int} (result : Lseek.checkedOffset maximum base shifted = some n)
    (cap : maximum ≤ maxFileOffset) : n ≤ maxFileOffset :=
  Nat.le_trans (checkedBound result) cap

theorem readRange {p req available bytes count : Nat} (range : TransferRangeValid p req)
    (le : count ≤ transferBound req available bytes) : p + count ≤ maxFileOffset := by
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans le (Nat.min_le_left ..)) p) range

private theorem maximum (f : OpenFile) (bounds : Option MaxBytesBounds) : writeMaximum f bounds ≤ maxFileOffset := by
  unfold writeMaximum
  split
  · exact Nat.min_le_left ..
  · decide

private theorem sealLimit (seals : FileSeals) (size pos count : Nat) :
    growSealAvailable seals size pos count ≤ count := by
  unfold growSealAvailable growSealAvailableIn
  split
  · rename_i sealed
    have endBound := (Bool.and_eq_true_iff.mp sealed).2
    have rounded := Nat.div_mul_le_self size BackingStore.pageSize
    simp only [decide_eq_true_eq] at endBound
    omega
  · exact Nat.le_refl _

/-- A nonempty append uses the effective file position, even if EOF exceeds
the signed maximum. In that case the allowed transfer count is zero. -/
theorem writeRange {f bounds limit pos req count seals size readable} (positive : 0 < count)
    (le : count ≤ min req (min maxRwCount (min (fileSizeAvailable limit pos req)
      (min (growSealAvailable seals size pos (truncatedCount f bounds limit pos req)) readable)))) :
    pos + count ≤ maxFileOffset := by
  simp only [Nat.le_min] at le
  have low := Nat.le_trans le.2.2.2.1 (sealLimit seals size pos _)
  simp only [truncatedCount,Nat.le_min] at low
  have cap := low.2.2.2
  have top := maximum f bounds
  omega

end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
