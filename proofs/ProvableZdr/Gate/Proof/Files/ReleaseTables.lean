import ProvableZdr.Gate.Proof.Files.SocketRelease
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Proof.Files
open LinuxUser LinuxUser.Syscalls

private def closeView (k : KernelData) := (k.fileSystem,k.tasks,k.fsContexts)

private theorem driver_file (k : KernelData) (fd) : closeView (k.releaseDriverFile fd) = closeView k := by
  unfold KernelData.releaseDriverFile
  repeat' first | rfl | exact irq_release_creation_tables k _ | split

private theorem driver_refs (k : KernelData) (fd) : closeView (k.releaseDriverReferences fd) = closeView k := by
  have irq (s : KernelData) : closeView (s.releaseEventfdIrqfd fd) = closeView s := by
    unfold KernelData.releaseEventfdIrqfd
    apply List.foldlRecOn (motive := fun u => closeView u = closeView s) _ _ rfl
    rintro u prev ⟨id,vm⟩ _; exact prev
  have io (s : KernelData) : closeView (s.releaseEventfdIoeventfds fd) = closeView s := by
    unfold KernelData.releaseEventfdIoeventfds
    apply List.foldlRecOn (motive := fun u => closeView u = closeView s) _ _ rfl
    rintro u prev ⟨id,vm⟩ _; exact prev
  unfold KernelData.releaseDriverReferences
  repeat' first | rfl | exact (io _).trans (irq _) | split

private theorem resource_tables (k : KernelData) (fd) : closeView
    (LinuxUserProofs.VM.releasedFileResources k fd) = closeView k := by
  unfold LinuxUserProofs.VM.releasedFileResources
  unfold KernelData.dropUnopenedPipes
  dsimp only
  apply Eq.trans (b := closeView ((k.releaseDriverFile fd).releaseDriverReferences fd)) _ ((driver_refs _ fd).trans (driver_file k fd))
  generalize (k.releaseDriverFile fd).releaseDriverReferences fd = base
  repeat' first | rfl | split

theorem release_file_tables (k : KernelData) (fd) : closeView (k.releaseOpenFile fd) = closeView k := by
  rw [KernelData.releaseOpenFile_eq]
  split
  · rfl
  · split <;> exact resource_tables k fd

theorem release_file_tree (k : KernelData) (fd) : (k.releaseOpenFile fd).fileSystem = k.fileSystem :=
  congrArg Prod.fst (release_file_tables k fd)

private theorem one_tables {k u : KernelData} {fd es} (_old : OnlyVsockSockets k)
    (run : k.releaseOpenFileE fd = .ok (u,es)) : closeView u = closeView k := by
  obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok run
  exact release_file_tables k fd

/-- The release used both by close and by descriptor replacement retains
the inode tree, tasks and filesystem contexts, including the last VSOCK close. -/
theorem release_checked_tables {k u : KernelData} {fd es} (_old : OnlyVsockSockets k)
    (run : k.releaseOpenFileCheckedE fd = .ok (u,es)) :
    (u.fileSystem,u.tasks,u.fsContexts) = (k.fileSystem,k.tasks,k.fsContexts) := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok run
  exact release_file_tables k fd

end ProvableZdr.Gate.Proof.Files
