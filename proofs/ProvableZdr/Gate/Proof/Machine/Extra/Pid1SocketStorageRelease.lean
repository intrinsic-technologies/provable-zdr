import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageDriver
import ProvableZdr.Gate.Proof.Files.SocketRelease

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.BootStorage
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

variable {shape : BootStorage.DescriptorStorage}
local notation "Tracked" => BootStorage.DescriptorStorage.Holds shape

private theorem refs {k : KernelData} (h : Tracked k) (fd : OpenFileId) :
    Tracked (k.releaseDriverReferences fd) := by
  unfold KernelData.releaseDriverReferences
  repeat' split <;> try exact h
  unfold KernelData.releaseEventfdIoeventfds
  apply List.foldlRecOn (motive := Tracked)
  · unfold KernelData.releaseEventfdIrqfd
    apply List.foldlRecOn (motive := Tracked) _ _ h
    rintro _ old ⟨_,_⟩ _; exact old
  · rintro _ old ⟨_,_⟩ _; exact old

private theorem resources {k : KernelData} (h : Tracked k) (fd : OpenFileId) :
    Tracked (VM.releasedFileResources k fd) := by
  have d : Tracked (k.releaseDriverFile fd) := by
    unfold KernelData.releaseDriverFile
    repeat first | exact h | exact irq h _ | split
  have old := refs d fd
  unfold VM.releasedFileResources
  dsimp only
  apply (fun {v : KernelData} (p : Tracked v) => show Tracked v.dropUnopenedPipes from p)
  cases got : k.openFiles.openFiles.get? fd with
  | none => exact old
  | some opened =>
    dsimp only
    cases tag : opened.target.testPipe with
    | isNot | unknown => exact old
    | is id => dsimp only; split <;> exact old

theorem releasePure {k : KernelData} (h : Tracked k) (f : OpenFileId) :
    Tracked (k.releaseOpenFile f) := by
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact h
  · have old := resources h f
    split
    all_goals exact old

theorem release {k u : KernelData} {f es} (h : Tracked k) (_net : OnlyVsockSockets k)
    (ran : k.releaseOpenFileCheckedE f = .ok (u,es)) : Tracked u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ran
  exact releasePure h f

theorem released {k u : KernelData} {fs es} (h : Tracked k) (_net : OnlyVsockSockets k)
    (ran : k.releaseOpenFilesChecked fs = .ok (u,es)) : Tracked u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ran
  exact KernelData.releaseFold_rec (fun g => Tracked g) h
    (fun g file v hg _ e => e ▸ releasePure hg file) fold

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.BootStorage
