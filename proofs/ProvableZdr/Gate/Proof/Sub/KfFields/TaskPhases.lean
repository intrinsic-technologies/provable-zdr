import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseReply
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseRun
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseResume
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseSchedule
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Across an accepted edge, the engine consumes any trap and only the selected
task can be executing user code or waiting for its syscall reply. -/
theorem step {s d u es} (mi : MachineInv s) (old : Batch.TaskPhases s)
    (edge : Engine.step P s d = .next u es) : Batch.TaskPhases u := by
  cases d with
  | run i => exact run mi old edge
  | reply answers => exact reply mi old edge
  | resume tid answers => exact resume mi old edge
  | schedule tid => exact schedule mi old edge
  | network sock event => exact network old edge
  | trigger id answers => exact (KernelFrame.accepted mi edge).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (KernelFrame.accepted mi edge).elim

/-- G2, using the machine facts archived at each source. -/
theorem of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : Batch.TaskPhases s :=
  SourceFacts.carriedState (fun _ loaded => boot loaded) (fun mi old edge => step mi old edge) inv src

end ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
