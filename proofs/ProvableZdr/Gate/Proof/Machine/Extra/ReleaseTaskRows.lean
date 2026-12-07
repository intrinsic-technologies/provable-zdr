import ProvableZdr.Gate.Proof.Files.MetadataRelease
import ProvableZdr.Gate.Proof.Machine.ChildDescriptors

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-! A retry trace permits an arbitrary input kernel. File release (on lean-x86 a pure update that
can erase the released description's socket) does not change task rows. -/

private structure Rows (k u : KernelData) : Prop where
  tasks : u.tasks = k.tasks

private theorem Rows.refl (k : KernelData) : Rows k k := ⟨rfl⟩
private theorem Rows.trans {a b c : KernelData} (ab : Rows a b) (bc : Rows b c) : Rows a c :=
  ⟨bc.tasks.trans ab.tasks⟩

private theorem releaseOpenFilePure (k : KernelData) (file : OpenFileId) :
    Rows k (k.releaseOpenFile file) :=
  ⟨(Quiet.releaseOpenFile_quiet k file).tasks⟩

private theorem releaseOpenFilesChecked {k u : KernelData} {files : List OpenFileId} {es : List Event}
    (ok : k.releaseOpenFilesChecked files = .ok (u, es)) : Rows k u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ok
  exact KernelData.releaseFold_trans Rows (Rows.refl k)
    (fun g file h _ => h.trans (releaseOpenFilePure g file)) fold

/-- File release keeps task rows, for every socket family and every list of descriptions. -/
theorem tasks_after_release {k u : KernelData} {files : List OpenFileId} {es : List Event}
    (run : k.releaseOpenFilesChecked files = .ok (u, es)) : u.tasks = k.tasks :=
  (releaseOpenFilesChecked run).tasks

end ProvableZdr.Gate.Proof.Extra.KernelStop
