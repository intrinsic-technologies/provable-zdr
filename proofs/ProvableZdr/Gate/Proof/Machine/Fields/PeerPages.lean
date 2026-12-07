import ProvableZdr.Gate.Proof.Sub.KfFields.PeerPagesSource
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.Proof.CrossTaskWalk
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame

/-! Forward machine field for peer-page separation. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Fields
namespace PeerPages

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : peerPages s.external := by
  exact peerPages_boot loaded

theorem step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    ProvableZdr.Gate.Proof.peerPages u.external :=
  peerPages_step mi.peerPages (KernelFrame.run mi step).pages

theorem step_reply_of_source {h s u es answers} (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es) : ProvableZdr.Gate.Proof.peerPages u.external :=
  Sub.KfFields.peerPages_reply_of_source src step

theorem step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ProvableZdr.Gate.Proof.peerPages u.external :=
  (KernelFrame.resume mi step).pages

theorem step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    ProvableZdr.Gate.Proof.peerPages u.external :=
  peerPages_step mi.peerPages
    (PageStep.schedule (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step)

theorem step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    ProvableZdr.Gate.Proof.peerPages u.external := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

theorem step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    ProvableZdr.Gate.Proof.peerPages u.external := by
  obtain ⟨tasks, spaces, backing, _⟩ := network_child_tables step
  have files : u.external.fileSystem = s.external.fileSystem :=
    congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.fileSystem)
      (EngineProjection.network_view step)
  exact peerPages_of_tables mi.peerPages tasks spaces files (by rw [backing]; exact Nat.le_refl _)

theorem step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    ProvableZdr.Gate.Proof.peerPages u.external := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
  contradiction

end PeerPages
end Fields

end ProvableZdr.Gate.Proof
