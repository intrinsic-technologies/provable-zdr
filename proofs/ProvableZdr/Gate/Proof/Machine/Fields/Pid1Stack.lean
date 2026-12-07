import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward

/-! Forward machine field for PID 1's call stack. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Fields
namespace Pid1Stack

theorem boot {b s} (ok : BootOk installed gateElf b) (loaded : sBoot installed gateElf b = some s) :
    Coverage.Pid1Stack s :=
  Coverage.Pid1Stack.boot ok loaded

theorem step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Coverage.Pid1Stack u := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

theorem step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Coverage.Pid1Stack u := Coverage.pid1Stack_network (h := h) mi.pid1Stack step

theorem step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Coverage.Pid1Stack u := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
  contradiction

end Pid1Stack
end Fields

end ProvableZdr.Gate.Proof
