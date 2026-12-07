import ProvableZdr.Gate.Proof.ReceiveRunSilent

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- PID 1 never enters the image-loading phase. The settled PID-1 field is
the sole premise needed by the receive-site census. -/
theorem pid1NotExec : Receive.Pid1NotExec := by
  intro h s w t _inv mi found
  exact Pid1SettledPhase.not_exec mi.pid1.settled found

end ProvableZdr.Gate.Proof
