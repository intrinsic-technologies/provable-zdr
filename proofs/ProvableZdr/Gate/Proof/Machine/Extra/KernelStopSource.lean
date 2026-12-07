import ProvableZdr.Gate.Proof.Sub.MTruncate.LiveOpen
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.File7WriteSource
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReporterWriteSource
import ProvableZdr.Gate.Proof.Sub.ChildSetup.SpaceExecSource

namespace ProvableZdr.Gate.Proof.InvariantExtra
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The fork-to-wait region excludes an open with a live child. The WEIGHTS
write wrapper also excludes an outstanding child at a model-file write. -/
theorem stop_step_from_source {h s w d u es} (selector : Extra.KernelStop.Wait4NotAnyAtIssue)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es) :
    Extra.KernelStop (h ++ [⟨s, d, u, es⟩]) u := by
  have reporter : Extra.KernelStop.IoFormation.ReporterWriteSource s := Sub.ChildSetup.reporterWriteSource inv src
  refine stop_step selector inv src
    (fun child found => Sub.MTruncate.noLiveOpen_of_region inv src child found)
    (Pid1Entries.file7WriteNoChild_of_source inv src) (Sub.ChildSetup.preExecUnmapped7 inv src) ?_ ?_ target step
  · intro tid c pending listed id t e f x sid row phase _ _ g raw
    exact Extra.KernelStop.IoFormation.connectApartAt Engine.prefixConfined c inv src reporter listed row phase raw sid
  · intro tid answers r c pending listed ran blocked rows sockets descs t wait row phase
    exact Extra.KernelStop.IoFormation.blockedOperandsAt c inv src reporter pending listed ran blocked rows sockets descs row phase

end ProvableZdr.Gate.Proof.InvariantExtra
