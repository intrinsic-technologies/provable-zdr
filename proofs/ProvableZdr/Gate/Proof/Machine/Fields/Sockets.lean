import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.Contracts.Socket.StepCases
import ProvableZdr.Gate.Contracts.Socket.Reply
import ProvableZdr.Gate.Proof.Network
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame

/-! Forward machine field `OnlyVsockSockets`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Fields
namespace Sockets

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : OnlyVsockSockets s.external := by
  intro id sock found
  rw [boot_socket_none loaded id] at found
  contradiction

theorem step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    OnlyVsockSockets u.external :=
  run_protocols_of_frame ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
    mi.pid1.pid1Process mi.defaultActions mi.sockets step

theorem step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    OnlyVsockSockets u.external :=
  (KernelFrame.resume mi step).sockets

theorem step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    OnlyVsockSockets u.external :=
  schedule_protocols_of_ready
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.sockets step

theorem step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    OnlyVsockSockets u.external := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

theorem step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    OnlyVsockSockets u.external := network_protocols mi.sockets step

theorem step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    OnlyVsockSockets u.external := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
  contradiction

end Sockets
end Fields

end ProvableZdr.Gate.Proof
