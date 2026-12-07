import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.Cases

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The lifetime invariant gives the init-only domain at a writable model-file call. -/
theorem pendingModelWriteDomain {h s w}
    (inv : Invariant installed h s w) (sites : IoSites h s)
    (call : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : (Engine.syscallNumber call.entry.context).toNat = 1) {f}
    (found : Quiet.rawFile? s.external (Engine.syscallArguments call.entry.context) = some f)
    (file : f.target = .file 7) (writable : f.Writable) : ProcessDomain s.external none := by
  exact sites.file7NoChild call pending nr f found file writable ▸ inv.endpoint.refined.lifetime.domain

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
