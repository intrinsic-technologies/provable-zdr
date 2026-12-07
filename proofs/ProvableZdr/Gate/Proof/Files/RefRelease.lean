import ProvableZdr.Gate.Proof.Files.RefCore
import ProvableZdr.Gate.LinuxLemmas.Close

/-! # Unconditional `RefKept` for open-file and process resource release

Proves `RefKept` unconditionally for `releaseOpenFile`, `releaseOpenFileChecked`,
`releaseOpenFilesChecked`, and `releaseDeparted`, stated on the old-shape views of `LinuxLemmas.Close`. -/

namespace ProvableZdr.Gate.Proof.Files.Ref
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

set_option quotPrecheck false
expose_eqn LinuxUser.ProcessExit LinuxUser.KernelData.retainBacking as retainBacking_eq

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem RefKept.notifyPipe (k : KernelData) (id : PipeId) (ev : BitVec 32) :
    RefKept k (k.notifyPipeReaders id ev) ∧ RefKept k (k.notifyPipeWriters id ev) := by
  constructor <;> (first | unfold KernelData.notifyPipeReaders | unfold KernelData.notifyPipeWriters) <;>
    exact RefKept.mapEpolls _ _

theorem RefKept.releaseOpenFilePure (k : KernelData) (file : OpenFileId) :
    RefKept k (k.releaseOpenFile file) := by
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact RefKept.refl _
  · split
    · exact (RefKept.releaseFileResourcesDirect k file).trans (RefKept.eraseSocket _ _)
    all_goals exact RefKept.releaseFileResourcesDirect k file

theorem RefKept.releaseOpenFileChecked {k u : KernelData} {file es}
    (ok : k.releaseOpenFileCheckedE file = .ok (u, es)) : RefKept k u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ok
  exact RefKept.releaseOpenFilePure k file

theorem RefKept.releaseOpenFilesChecked {k u : KernelData} {files es}
    (ok : k.releaseOpenFilesChecked files = .ok (u, es)) : RefKept k u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ok
  exact KernelData.releaseFold_trans RefKept (RefKept.refl k)
    (fun g file h _ => h.trans (RefKept.releaseOpenFilePure g file)) fold

theorem RefKept.releaseDeparted {k u : KernelData} {tasks es}
    (ok : k.releaseDepartedE tasks = .ok (u, es)) : RefKept k u :=
  KernelData.releaseDeparted_rec (RefKept k) (RefKept.refl k)
    (fun _ _ _ _ h sp _ fs => h.trans (RefKept.of_erase (spaces := sp) (contexts := fs)))
    (fun g file h => h.trans (RefKept.releaseOpenFilePure g file))
    (fun _ _ h => h.trans RefKept.of_fields) (fun _ _ h => h.trans RefKept.of_fields)
    (KernelData.releaseDepartedE_ok ok).1

end ProvableZdr.Gate.Proof.Files.Ref
