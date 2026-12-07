import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Proof.Sub.KfFields.LaunchSettings
import LinuxUserProofs.Process.ProfileControls

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls.Memory

/-- The deployment and every accepted transition retain the always-overcommit
policy used for mapping either shmem inode. -/
theorem chargeAllowed {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (file : FileId) :
    Mmap.chargeGap? s.external file = none := by
  have boot {b s} (loaded : sBoot installed gateElf b = some s) : s.external.overcommit = .known .always := by
    have fromLoad {arg cfg ch s} (load : Loader.load P Qemu.image arg cfg ch pid1 = .ok s)
        (policy : (Loader.build P Qemu.image arg cfg ch pid1).external.overcommit = .known .always) :
        s.external.overcommit = .known .always := by
      rwa [VM.load_ok_eq_build load Qemu.image_static]
    unfold sBoot at loaded
    rw [Qemu.read_image] at loaded
    exact fromLoad (LinuxLemmas.loadInit_ok (LinuxLemmas.loadInit_ok_of_some loaded)) rfl
  have mode : s.external.overcommit = .known .always := by
    apply SourceFacts.carried (X := fun _ s => s.external.overcommit = .known .always)
      (fun _ loaded => boot loaded) _ inv src
    intro hist before cursor d u es prior facts old edge
    have host := Sub.KfFields.HostSettings.step prior facts.machine edge
    simpa only [KernelData.overcommit,host] using old
  unfold Mmap.chargeGap?
  rw [mode]
  split <;> first | rfl | (split <;> rfl)

end ProvableZdr.Gate.Proof.EngineProjectionCases
