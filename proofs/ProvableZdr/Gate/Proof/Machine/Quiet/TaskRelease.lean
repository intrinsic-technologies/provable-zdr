import ProvableZdr.Gate.Proof.Machine.Quiet.FileRelease
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Retain

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem OpenRelease.inodes {k u : KernelData} (released : OpenRelease k u) : Files.InodeFrame k u :=
  ⟨released.files, fun _ _ _ _ => by rw [released.backing]⟩

theorem OpenRelease.sealed {k u : KernelData} (released : OpenRelease k u) (held : FilePagesSealed k) :
    FilePagesSealed u := by
  exact held.same released.files (by rw [released.backing]) released.spaces

/-- Dropping an address space or collecting backing keeps all bytes referenced by a file.
The remaining mappings still satisfy the source's sealed-page condition. -/
theorem released_task_files {k u : KernelData} {t es} (sealed : FilePagesSealed k) (nk : VM.NoKvm k)
    (ran : k.releaseDepartedE [t] = .ok (u,es)) :
    Files.InodeFrame k u ∧ FilePagesSealed u ∧ VM.NoKvm u := by
  let held := fun v => Files.InodeFrame k v ∧ FilePagesSealed v ∧ VM.NoKvm v
  have extend {v w : KernelData} (h : held v) (one : OpenRelease v w) : held w :=
    ⟨h.1.trans one.inodes, one.sealed h.2.1, one.noKvm h.2.2⟩
  apply KernelFrame.release_fold (A := held) (old := ⟨.refl _,sealed,nk⟩) (ran := ran)
  constructor
  · intro v h id f
    exact extend h .of_fields
  · rintro v h time last (rfl | rfl)
    · exact extend h .of_fields
    · refine ⟨h.1.trans ⟨rfl, ?_⟩, h.2.1.same rfl rfl rfl, ⟨h.2.2.files,h.2.2.vms⟩⟩
      intro pb used off bound
      exact KernelFrame.retain_referenced_read (k := {v with time}) (.inl used) bound
  · rintro v fd h ⟨last, events⟩ result
    exact extend h (.releaseOpenFileChecked result)
  · rintro v fd h ⟨last, events⟩ result
    exact extend h (.releaseOpenFile result)
  · intro v h task sp ft fs spaces _ _
    rcases spaces with rfl | ⟨rfl,_⟩
    · exact extend h .of_fields
    · refine ⟨⟨h.1.tree, h.1.bytes⟩, h.2.1.of_spaces rfl rfl ?_, ⟨h.2.2.files,h.2.2.vms⟩⟩
      intro id space found
      simp only [KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at found ⊢
      split at found <;> first | contradiction | exact found

end ProvableZdr.Gate.Proof.Quiet
