import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward

/-! Forward machine field for PID 1's context. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Fields
namespace Pid1Ctx

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : Coverage.Pid1Ctx s :=
  Coverage.Pid1Ctx.boot loaded

theorem step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Coverage.Pid1Ctx u :=
  mi.pid1Ctx.of_frame inv.reached (Pid1Phase.reply inv mi step) (Pid1Phase.reply_send inv mi step)

theorem step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es)
    (source : Pid1Phase.ResumeSendSource (s := s) (tid := tid) (answers := answers) mi) :
    Coverage.Pid1Ctx u :=
  mi.pid1Ctx.of_frame inv.reached (Pid1Phase.resume inv mi step)
    (Pid1Phase.resume_send inv mi step source)

theorem step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Coverage.Pid1Ctx u :=
  mi.pid1Ctx.of_frame inv.reached (Pid1Phase.schedule inv mi step)
    (mi.pid1Ctx.sendWaitNumber.of_kept (ScheduleRows.schedule
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step).waits)

theorem step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Coverage.Pid1Ctx u := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

theorem step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Coverage.Pid1Ctx u := Coverage.pid1Ctx_network (h := h) mi.pid1Ctx step

theorem step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Coverage.Pid1Ctx u := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
  contradiction

end Pid1Ctx
end Fields

end ProvableZdr.Gate.Proof
