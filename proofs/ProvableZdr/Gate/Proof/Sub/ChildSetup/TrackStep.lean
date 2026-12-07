import ProvableZdr.Gate.Proof.Sub.ChildSetup.KernelStep
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ParentRun

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack

/-- The instruction cases use the source register and memory rows. Kernel cases
read the fork facts at their own edge or at its cut in the same archive. -/
theorem childTrack_step_of_kernel {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (kernel : KernelCase s u es d → ChildTrack rules (h ++ [⟨s,d,u,es⟩]) u) :
    ChildTrack rules (h ++ [⟨s,d,u,es⟩]) u := by
  have forkSources : ForkSources h := by
    intro pre e tail cut
    obtain ⟨machine, fields⟩ := (src.past cut).1
    exact ⟨machine, fields.prefixRest.bssValid, fields.pendingFork, fields.childTrack, fields.transfers⟩
  have classified := step_of_case inv src.machine src.prefixMachine src.extra.transfers src.extra.childTrack
    forkSources src.extra.pendingFork src.extra.prefixRest.bssValid step
  by_cases runs : ∃ i, d = .run i
  · obtain ⟨i, rfl⟩ := runs
    by_cases parent : Control.selected s
    · exact childTrack_parent_run inv src parent step
    · exact classified (childRunCase inv src parent step)
  · exact childTrack_kernel inv src (fun i eq => runs ⟨i, eq⟩) step classified kernel

end ProvableZdr.Gate.Proof.Sub.ChildSetup
