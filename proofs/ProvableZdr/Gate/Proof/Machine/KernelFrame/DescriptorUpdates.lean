import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorOps
import ProvableZdr.Gate.Proof.Machine.ScheduleRows

namespace ProvableZdr.Gate.Proof.KernelFrame.DescriptorOps
open Spec Spec.Gate LinuxUser LinuxUserProofs

variable {origin k : KernelData}

theorem modifyTask (h : DescriptorOps origin k) (id) (f : Task → Task)
    (phase : ∀ t, (f t).phase = t.phase) : DescriptorOps origin (k.modifyTask id f) := by
  apply h.trans
  refine ⟨.same, ?_, ⟨h.free.files, h.free.vms⟩, rfl⟩
  intro j t found live
  rw [task?_modifyTask] at found
  split at found
  · subst j
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨old, was, by simpa only [Task.exitWork, phase] using live⟩
  · exact ⟨t, found, live⟩

theorem offset (h : DescriptorOps origin k) {id file} (was : k.openFiles.openFiles.get? id = some file)
    (n : Nat) : DescriptorOps origin (k.setOpenFileOffset id file n) := by
  apply h.trans
  refine ⟨EntriesKept.of_tables rfl ?_, fun _ t hit live => ⟨t, hit, live⟩, ⟨?_, h.free.vms⟩, rfl⟩
  · intro fd present
    simp only [KernelData.setOpenFileOffset, OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert]
    split <;> first | rfl | exact present
  · intro fd opened got obj
    simp only [KernelData.setOpenFileOffset, OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert] at got
    split at got
    · cases got; exact h.free.files id file was obj
    · exact h.free.files fd opened got obj

theorem epolls (h : DescriptorOps origin k) (f : Epoll.State → Epoll.State) :
    DescriptorOps origin {k with openFiles := k.openFiles.mapEpolls f} := by
  refine h.trans ⟨EntriesKept.of_tables rfl ?_, fun _ t hit live => ⟨t, hit, live⟩, VM.noKvm_mapEpolls h.free f, rfl⟩
  exact fun id was => (EntriesKept.mapEpolls k.openFiles f id).trans was

private theorem fill (h : DescriptorOps origin k) (file : FileId) (indices : List Nat) :
    DescriptorOps origin (k.fillHoles file indices) := by
  induction indices generalizing k with
  | nil => exact h
  | cons i tail ih =>
    unfold KernelData.fillHoles
    rw [List.foldl_cons]
    apply ih
    repeat' first | exact h | exact h.trans (.same h.free) | split

theorem syncFile (h : DescriptorOps origin k) (file : FileId) : DescriptorOps origin (k.syncFile file) := by
  unfold KernelData.syncFile
  generalize k.spaces.foldl (init := ([] : List Nat)) _ = indices
  dsimp only
  split
  · exact h
  · split
    · have mid := fill h file indices
      exact mid.trans (.same mid.free)
    · exact fill h file _

theorem scheduleRows {u : KernelData} (h : DescriptorOps origin k) (rows : ScheduleRows.Kept k u)
    (free : VM.NoKvm u) : DescriptorOps origin u := by
  refine h.trans ⟨.same rows.tables rows.opened, ?_, free, rows.tables⟩
  intro id t now live
  obtain ⟨old, hit, ok⟩ := rows.queues.tasks id t now
  exact ⟨old, hit, (ok live).1⟩

end ProvableZdr.Gate.Proof.KernelFrame.DescriptorOps
