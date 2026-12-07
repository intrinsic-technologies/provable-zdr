import ProvableZdr.Gate.Proof.Sub.ParkedPid1.SwitchInWire
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.SwitchInChildReads

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Restore the wire at a switch to PID 1 using the induction's source and its archived
prefixes. Each child handler takes its prefix and isolation from its own source edge. -/
theorem switchIn_wire_of_source {h s w u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (step : Engine.step P s (.schedule pid1) = .next u es)
    (quiet : NoEmission h s (.schedule pid1) u es) (off : s.external.current ≠ some pid1)
    (fds : SourceFdFrame) (peer : ParkedSessionPeer) :
    WireRefinement installed (h ++ [⟨s,.schedule pid1,u,es⟩]) u w := by
  apply switchIn_wire inv src hist step quiet off
  refine parkedWireStepAt_of_sourceReads (fun _ facts => facts.extra.parentIsolation) ?_ @fds @peer
  intro pre before cursor answers after events ctx prior facts _ _ _ a b _ read
  exact switchIn_childReads prior facts read

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
