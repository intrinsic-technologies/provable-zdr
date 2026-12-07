import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SealedNoKvm
import ProvableZdr.Gate.Proof.Machine.Quiet.ResumeInodes
import ProvableZdr.Gate.Proof.Machine.Quiet.TaskRelease

/-! # Exit edits keep `SN`

Local copies of `released_task_sn`, `sn_of_edit` and `from_snEdit`
(`Sub/CatalogFrames/MiscExec.lean`), without that file's walk hooks, for `WriteSNSock`'s
`Exit.fatal` (a `SIGPIPE` that kills the writer's group). -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Sub.CatalogFrames
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000

/-- A departed task's release, as `released_task_files`: each step is an `OpenRelease`, a
retained backing read, or a dropped space. -/
theorem releasedTaskSN {k u : KernelData} {t es} (ran : k.releaseDepartedE [t] = .ok (u, es)) :
    SN k u := by
  apply KernelFrame.release_fold (A := SN k) (old := SN.refl k) (ran := ran)
  constructor
  · intro v h id f
    exact h.trans (SN.of_release .of_fields)
  · rintro v h time last (rfl | rfl)
    · exact h.trans (SN.of_release .of_fields)
    · refine h.trans ⟨fun sealed => ⟨⟨rfl, ?_⟩, sealed.same rfl rfl rfl⟩, fun free => ⟨free.files, free.vms⟩⟩
      intro pb used off bound
      exact KernelFrame.retain_referenced_read (k := {v with time}) (.inl used) bound
  · rintro v fd h ⟨last, events⟩ result
    exact h.trans (SN.of_release (.releaseOpenFileChecked result))
  · rintro v fd h ⟨last, events⟩ result
    exact h.trans (SN.of_release (.releaseOpenFile result))
  · intro v h task sp ft fs spaces _ _
    rcases spaces with rfl | ⟨rfl, _⟩
    · exact h.trans (SN.of_release .of_fields)
    · refine h.trans ⟨fun sealed => ⟨⟨rfl, fun _ _ _ _ => rfl⟩, sealed.of_spaces rfl rfl ?_⟩,
        fun free => ⟨free.files, free.vms⟩⟩
      intro id space found
      simp only [KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at found ⊢
      split at found <;> first | contradiction | exact found

/-- Every exit or exec edit keeps the files, the sealed pages and the absence of KVM objects. -/
theorem snOfEdit {k u : KernelData} (e : ExitEffects.Edit k u) : SN k u := by
  induction e with
  | tables eq =>
    simp only [ExitNotify.resources, Prod.mk.injEq] at eq
    obtain ⟨_, fs, back, spaces, _, opened, vm⟩ := eq
    exact SN.of_fields fs back spaces (by rw [opened]) (by rw [vm])
  | stores h => exact SN.of_stores h
  | release ran => exact releasedTaskSN ran
  | install layout exe input choice file sid fs back spaces opened kvm =>
    refine ⟨fun sealed => ⟨⟨fs, fun p used off bound => ?_⟩,
      sealed_installImage sealed layout exe input choice file.1 file.2 sid fs back spaces⟩,
      fun free => ⟨by simpa only [opened] using free.files, by rw [kvm]; exact free.vms⟩⟩
    rw [back]
    exact image_reads_below layout exe input choice _ file.1 file.2 (sealed.allocated p used) bound
  | trans _ _ a b => exact a.trans b

theorem fromSnEdit {k : KernelData} {α : Type} {op : SysM α}
    (h : ∀ base, ExitEffects.Keeps base op) : From SN k op := by
  intro ctx last v prior ran
  exact prior.trans (snOfEdit (h ctx.kernel (ctx := ctx) (.tables rfl) ran))

end ProvableZdr.Gate.Proof.Quiet.Handlers
