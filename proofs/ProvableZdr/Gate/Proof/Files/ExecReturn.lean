import ProvableZdr.Gate.Proof.Files.ExecInstall
import ProvableZdr.Gate.Proof.Files.DefaultDelivery
import ProvableZdr.Gate.Proof.Files.MetadataOpen

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- After a successful install the restored process can have a pending signal.
The completion uses the task selected by the new image, including de-threading. -/
theorem exec_complete_frame {p : Machine.Platform} {s u : KernelState} {tid es r ip sp}
    (out : r.outcome = .executes ip sp) (ready : DeliveryReady r.kernel)
    (step : Engine.completeSyscall p s tid r = .next u es) : CopyFrame r.kernel u.external := by
  unfold Engine.completeSyscall Rseq.guardTransition at step
  rw [out] at step
  repeat' first | contradiction | exact default_delivery_frame ready step | split at step

namespace ExecInstall

end ExecInstall
end ProvableZdr.Gate.Proof.Files
