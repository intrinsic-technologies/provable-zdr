import ProvableZdr.Gate.Contracts.BootEntry
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.Contracts.Socket.StepCases
import ProvableZdr.Gate.Proof.Network
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame

/-! Forward machine field `EngineSocketFree`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Fields
namespace EngineSockets

theorem boot {b s} (ok : BootOk installed gateElf b) (loaded : sBoot installed gateElf b = some s) :
    EngineSocketFree s :=
  (GateContract.bootEntry ok loaded).2

theorem step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    EngineSocketFree u :=
  engine_socket_free_of_run ProvableZdr.Gate.FrameProofs.generatedPlatformFrame mi.engineSockets
    mi.pid1.pid1Process mi.defaultActions step

theorem step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (source : Extra.ChildSource s) (step : Engine.step P s (.reply answers) = .next u es) :
    EngineSocketFree u := by
  obtain ⟨gate, fds, _⟩ := ChildCases.childFields_step_reply inv mi source step
  intro tid task space found mapped engine fd file held id
  have exe : childExecutable u tid = some 4 := by simp [childExecutable, found, mapped, engine]
  by_cases init : tid = pid1
  · subst tid
    exact (gate.notEngine exe).elim
  · exact (fds.engine tid fd file init exe held).not_socket id

theorem step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    EngineSocketFree u := by
  obtain ⟨gate, fds, _⟩ := ChildCases.childFields_step_resume inv mi step
  intro engineTid task space found mapped engine fd file held id
  have exe : childExecutable u engineTid = some 4 := by
    simp [childExecutable, found, mapped, engine]
  by_cases init : engineTid = pid1
  · subst engineTid
    exact (gate.notEngine exe).elim
  · exact (fds.engine engineTid fd file init exe held).not_socket id

theorem step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    EngineSocketFree u :=
  engine_socket_free_of_schedule
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.engineSockets step

theorem step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    EngineSocketFree u := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

theorem step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    EngineSocketFree u :=
  socketFree_of_view (EngineProjection.network_view step) mi.engineSockets

theorem step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    EngineSocketFree u := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
  contradiction

end EngineSockets
end Fields

end ProvableZdr.Gate.Proof
