import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadLoopsHeader
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadLoopsBody

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Pid1Entries Sub.Kept

/-- A selected read-loop arrival preserves the parent wire refinement. -/
theorem read_loops {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es)
    (ordinary : s.RIP ∉ CallSetup.syscallPCs) (on : Control.selected u)
    (target : u.RIP.toNat ∈ [ReleasePC.headerLoop, ReleasePC.headerRead,
      ReleasePC.bodyLoop, ReleasePC.bodyRead]) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at target
  rcases target with target | target | target | target
  · exact read_loops_header_loop inv src hist sel run quiet ordinary on target
  · exact read_loops_header_read inv src hist sel run quiet ordinary on target
  · exact read_loops_body_loop inv src hist sel run quiet ordinary on target
  · exact read_loops_body_read inv src hist sel run quiet ordinary on target

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
