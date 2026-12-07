import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Sub.KfChild.ReadWaitsSig
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # `ChildFds`: a forward machine field

Each decision kind is proved in `Machine/ChildCases.lean`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Fields
namespace ChildFds

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : ChildFds s :=
  ProvableZdr.Gate.Proof.ChildFds.boot loaded

theorem step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    ChildFds u :=
  ChildCases.childFds_step_run inv mi step

theorem step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (source : Extra.ChildSource s) (backed : KernelFrame.AllEntriesBacked s.external)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ChildFds u :=
  ChildCases.childFds_step_reply inv mi source backed step

theorem step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ChildFds u :=
  ChildCases.childFds_step_resume inv mi step

theorem step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    ChildFds u :=
  ChildCases.childFds_step_schedule inv mi step

theorem step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    ChildFds u := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

theorem step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    ChildFds u := mi.childFds.of_network step

theorem step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    ChildFds u := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
  contradiction


end ChildFds
end Fields

end ProvableZdr.Gate.Proof
