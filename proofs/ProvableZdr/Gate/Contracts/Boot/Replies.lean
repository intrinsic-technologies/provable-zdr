import ProvableZdr.Gate.Contracts.Boot.Initial
import ProvableZdr.Gate.Contracts.Wire.Covered

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Invalid oracle answers reject the decision. An explicit environment
boundary also satisfies the gate post. An errno return executes a real edge. -/
inductive QuietStop : Syscalls.Stop → Prop where
  | input (err) : QuietStop (.input err)
  | environment (reason) : QuietStop (.environment reason)

end ProvableZdr.Gate.Proof.Boot
