import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop
import LinuxUserProofs.VM.Close

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.VM

/-- No epoll scan can watch the last transfer reference in the gate's file table. -/
theorem transfer_unwatched {k : KernelData} (files : usableFiles k) (id : OpenFileId) :
    k.openFileWatchedByScanningEpoll id = false := by
  apply List.any_eq_false.mpr
  rintro ⟨key, opened⟩ member
  have target := files key opened (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)
  cases shape : opened.target <;> simp [shape, OpenTarget.testEpoll] at target ⊢

/-- Releasing the saved reference leaves task rows untouched. A last pipe file
has ordinary resource cleanup. A last VSOCK file releases the live endpoint. -/
theorem release_transfer {k : KernelData} {file opened} (clean : NoKvm k)
    (noScan : k.openFileWatchedByScanningEpoll file = false)
    (row : k.openFiles.openFiles.get? file = some opened)
    (kind : (∃ p, opened.target = .pipe p) ∨ ∃ id sock state, opened.target = .socket id ∧
      k.socket? id = some sock ∧ sock.protocolState = .vsock state) :
    ∃ u events, k.releaseOpenFileCheckedE file = .ok (u,events) ∧ u.tasks = k.tasks ∧ NoKvm u := by
  have gap : k.pipeReleaseGap? file = none := by
    unfold KernelData.pipeReleaseGap?
    rw [noScan]
    repeat' split
    all_goals first | rfl | contradiction | (simp at *; done) | simp_all
  have kept := KernelData.releaseOpenFile_kept clean file
  refine ⟨k.releaseOpenFile file, KernelData.releaseOutputs k (k.releaseOpenFile file), ?_,
    kept.tasks, kept.noKvm⟩
  rw [KernelData.releaseOpenFileCheckedE_of_gap gap]
  rfl

/-- Transfer waits have one retained open description. Its release order can
therefore only keep it or perform the single checked final release. -/
theorem release_single {k : KernelData} {file : OpenFileId} {wait : Wait} (clean : NoKvm k)
    (order : wait.releaseOrder k.openFileHeld = [file].filter (fun f => !k.openFileHeld f))
    (one : ∃ u events, k.releaseOpenFileCheckedE file = .ok (u,events) ∧ u.tasks = k.tasks ∧ NoKvm u) :
    ∃ u events, k.releaseOpenFilesChecked (wait.releaseOrder k.openFileHeld) = .ok (u,events) ∧
      u.tasks = k.tasks ∧ NoKvm u := by
  rw [order]
  cases held : k.openFileHeld file with
  | true =>
    exact ⟨k, KernelData.releaseOutputs k k, by
      simp [held, KernelData.releaseOpenFilesChecked, List.foldlM, pure, Except.pure], rfl, clean⟩
  | false =>
    obtain ⟨u, es, next, rows, noKvm⟩ := one
    obtain ⟨gap, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok next
    have step : k.releaseOpenFileChecked file = .ok (k.releaseOpenFile file) := by
      rw [KernelData.releaseOpenFileChecked_eq, gap] <;> rfl
    exact ⟨_, KernelData.releaseOutputs k (k.releaseOpenFile file), by
      simp [held, KernelData.releaseOpenFilesChecked, List.foldlM, step, bind,
        Except.bind, pure, Except.pure], rows, noKvm⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
