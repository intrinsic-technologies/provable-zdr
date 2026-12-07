import ProvableZdr.Gate.Proof.Files.Dispatch
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- Last close may remove a socket. A subsequent lookup can only see a record
which already occupied that ID. -/
def SocketSurvivors (before after : KernelData) : Prop :=
  ∀ id sock, after.socket? id = some sock → before.socket? id = some sock

theorem SocketSurvivors.refl (k : KernelData) : SocketSurvivors k k := fun _ _ h => h

theorem SocketSurvivors.trans {a b c} (ab : SocketSurvivors a b) (bc : SocketSurvivors b c) :
    SocketSurvivors a c := fun id sock found => ab id sock (bc id sock found)

theorem SocketSurvivors.protocols {a b} (kept : SocketSurvivors a b) (prior : OnlyVsockSockets a) :
    OnlyVsockSockets b := fun id s h => prior id s (kept id s h)

theorem release_resource_sockets (k : KernelData) (file) :
    (LinuxUserProofs.VM.releasedFileResources k file).sockets = k.sockets :=
  KernelData.releasedFileResources_sockets k file

/-- A socket the released state holds was there before, unchanged. -/
theorem release_file_survivors (k : KernelData) (file : OpenFileId) :
    SocketSurvivors k (k.releaseOpenFile file) :=
  fun _ _ found => KernelData.releaseOpenFile_socket? found

theorem release_one_survivors {k u : KernelData} {file events} (_prior : OnlyVsockSockets k)
    (ran : k.releaseOpenFileE file = .ok (u,events)) : SocketSurvivors k u := by
  obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok ran
  exact release_file_survivors k file

theorem release_open_survivors {k u : KernelData} {file events} (_prior : OnlyVsockSockets k)
    (ran : k.releaseOpenFileCheckedE file = .ok (u,events)) : SocketSurvivors k u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ran
  exact release_file_survivors k file

theorem release_many_survivors {k u : KernelData} {fds es} (_prior : OnlyVsockSockets k)
    (ran : k.releaseOpenFilesChecked fds = .ok (u,es)) : SocketSurvivors k u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ran
  exact KernelData.releaseFold_trans SocketSurvivors (.refl _)
    (fun _ file kept _ => kept.trans (release_file_survivors _ file)) fold

end ProvableZdr.Gate.Proof.Files
