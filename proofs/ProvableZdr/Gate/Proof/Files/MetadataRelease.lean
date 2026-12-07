import ProvableZdr.Gate.Proof.Files.MetadataCore

/-! # Unconditional `MetaKept` for open-file and process resource release

Proves `MetaKept` (identical `fileSystem.metadata` and preserved `defaultActions`) unconditionally
for `releaseOpenFile`, `releaseOpenFileChecked`, `releaseOpenFilesChecked`, and `releaseDeparted`,
stated on the old-shape views of `LinuxLemmas.Close`. -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

set_option quotPrecheck false
expose_eqn LinuxUser.ProcessExit LinuxUser.KernelData.retainBacking as retainBacking_eq

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem MetaKept.notifyPipe (k : KernelData) (id : PipeId) (ev : BitVec 32) :
    MetaKept k (k.notifyPipeReaders id ev) ∧ MetaKept k (k.notifyPipeWriters id ev) := by
  constructor <;> (first | unfold KernelData.notifyPipeReaders | unfold KernelData.notifyPipeWriters) <;>
    exact MetaKept.of_fields

private theorem releaseDriver_meta (k : KernelData) (file : OpenFileId) :
    MetaKept k ((k.releaseDriverFile file).releaseDriverReferences file) := by
  have h1 : MetaKept k (k.releaseDriverFile file) := by
    unfold KernelData.releaseDriverFile
    split
    · split
      · rename_i _ _ vmId _
        have eq := (privconst% ProvableZdr.Gate.Proof.Files.Dispatch ProvableZdr.Gate.Proof.Files.irq) k vmId
        exact MetaKept.of_fs_procs (congrArg (fun v => v.2.1) eq) (congrArg (fun v => v.2.2.2.2.2) eq)
      · exact MetaKept.refl _
      · exact MetaKept.refl _
      · exact MetaKept.refl _
      · exact MetaKept.refl _
    · exact MetaKept.refl _
  have h2 (u : KernelData) : MetaKept u (u.releaseDriverReferences file) := by
    have hirq (x : KernelData) : MetaKept x (x.releaseEventfdIrqfd file) := by
      unfold KernelData.releaseEventfdIrqfd
      exact List.foldlRecOn (motive := MetaKept x) x.drivers.kvm.vms.toList _ (MetaKept.refl x)
        (fun a ih _ _ => ih.trans MetaKept.of_fields)
    have hio (x : KernelData) : MetaKept x (x.releaseEventfdIoeventfds file) := by
      unfold KernelData.releaseEventfdIoeventfds
      exact List.foldlRecOn (motive := MetaKept x) x.drivers.kvm.vms.toList _ (MetaKept.refl x)
        (fun a ih _ _ => ih.trans MetaKept.of_fields)
    unfold KernelData.releaseDriverReferences
    repeat' first | exact MetaKept.refl _ | exact (hirq _).trans (hio _) | split
  exact h1.trans (h2 _)

private theorem releaseFileResources_meta (k : KernelData) (file : OpenFileId) :
    MetaKept k (LinuxUserProofs.VM.releasedFileResources k file) := by
  unfold LinuxUserProofs.VM.releasedFileResources
  dsimp only
  have h0 : MetaKept k { (k.releaseDriverFile file).releaseDriverReferences file with
      openFiles := ((k.releaseDriverFile file).releaseDriverReferences file).openFiles.erase file } :=
    (releaseDriver_meta k file).trans MetaKept.of_fields
  have hdrop (u : KernelData) : MetaKept u u.dropUnopenedPipes := by
    unfold KernelData.dropUnopenedPipes; exact MetaKept.of_fields
  refine (MetaKept.trans h0 ?_).trans (hdrop _)
  repeat' first
    | exact MetaKept.refl _
    | exact (MetaKept.notifyPipe _ _ _).1.trans (MetaKept.notifyPipe _ _ _).2
    | split

theorem MetaKept.releaseOpenFilePure (k : KernelData) (file : OpenFileId) :
    MetaKept k (k.releaseOpenFile file) := by
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact MetaKept.refl _
  · split
    · exact (releaseFileResources_meta k file).trans MetaKept.of_fields
    all_goals exact releaseFileResources_meta k file

theorem MetaKept.releaseOpenFileChecked {k u : KernelData} {file es}
    (ok : k.releaseOpenFileCheckedE file = .ok (u, es)) : MetaKept k u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ok
  exact MetaKept.releaseOpenFilePure k file

theorem MetaKept.releaseDeparted {k u : KernelData} {tasks es}
    (ok : k.releaseDepartedE tasks = .ok (u, es)) : MetaKept k u :=
  KernelData.releaseDeparted_rec (MetaKept k) (MetaKept.refl k)
    (fun _ _ _ _ h _ _ _ => h.trans MetaKept.of_fields)
    (fun g file h => h.trans (MetaKept.releaseOpenFilePure g file))
    (fun _ _ h => h.trans MetaKept.of_fields) (fun _ _ h => h.trans MetaKept.of_fields)
    (KernelData.releaseDepartedE_ok ok).1

end ProvableZdr.Gate.Proof.Files
