import ProvableZdr.Gate.Contracts.Cleanup.Signals
import ProvableZdr.Gate.Contracts.Cleanup.Quiet

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser

/-- At the endpoint of a gate invariant, including inside a live request or
while the child runs, init has empty private and shared queues and no wakeup. -/
theorem pid1_signals_quiet {h s w} (inv : Invariant installed h s w) :
    Pid1SignalsQuiet s.external := inv.endpoint.pid1Quiet

end ProvableZdr.Gate.Proof.Cleanup
