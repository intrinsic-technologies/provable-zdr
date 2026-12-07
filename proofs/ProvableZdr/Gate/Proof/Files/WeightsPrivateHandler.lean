import ProvableZdr.Gate.Proof.Files.WeightsBufferAccess

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private def drivers (k : KernelData) := (k.openFiles,k.drivers.kvm)

private theorem fill_drivers (k : KernelData) (file indices) : drivers (k.fillHoles file indices) = drivers k := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u => drivers u = drivers k) _ _ rfl
  intro u ih i _
  repeat' first | exact ih | split

private theorem sync_drivers (k : KernelData) (file) : drivers (k.syncFile file) = drivers k := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try rfl
  split <;> exact fill_drivers k file _

private theorem write_no_kvm {k : KernelData} (clean : VM.NoKvm k) (file pos bytes) :
    VM.NoKvm (k.writeFile file pos bytes) := by
  have same : drivers (k.writeFile file pos bytes) = drivers k := by
    unfold KernelData.writeFile
    split <;> try rfl
    split <;> first | rfl | apply sync_drivers
  have descriptors : (k.writeFile file pos bytes).openFiles = k.openFiles := congrArg Prod.fst same
  have kvm : (k.writeFile file pos bytes).drivers.kvm = k.drivers.kvm := congrArg Prod.snd same
  exact ⟨fun id ofd found => clean.files id ofd (by simpa only [descriptors] using found), by rw [kvm]; exact clean.vms⟩

end ProvableZdr.Gate.Proof.Files
