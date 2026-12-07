import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Invariant.TimerGenerated
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward

/-! Forward machine field `Timerfd.NoTimerfd`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Fields
namespace Timers

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : Timerfd.NoTimerfd s.external := by
  exact Timerfd.timers_boot loaded

theorem step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Timerfd.NoTimerfd u.external :=
  Timerfd.generated_frames.run mi.pid1.pid1Process mi.timers step

theorem step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Timerfd.NoTimerfd u.external :=
  (KernelFrame.reply mi step).timers

theorem step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Timerfd.NoTimerfd u.external :=
  mi.timers.of_kept_files (KernelFrame.resume mi step).files

theorem step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Timerfd.NoTimerfd u.external :=
  Timerfd.generated_frames.schedule mi.pid1.pid1Process mi.timers step

theorem step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Timerfd.NoTimerfd u.external := Timerfd.timers_step_trigger mi.timers.unarmed step

theorem step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Timerfd.NoTimerfd u.external := Timerfd.timers_step_network mi.timers step

theorem step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Timerfd.NoTimerfd u.external := Timerfd.timers_step_reapExternal mi.timers step

end Timers
end Fields

end ProvableZdr.Gate.Proof
