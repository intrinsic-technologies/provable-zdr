import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CallFrames
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildGateCalls
import ProvableZdr.Gate.Proof.Sub.KfChild.QuietReply
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward

/-! # `ChildCalls`: a forward machine field

The run case uses the source facts available at the induction step to identify a child's
measured syscall. The other cases preserve the saved entry across kernel decisions.

The engine half at the target of a run or a reply is a premise here (`step_run_of_engine`,
`step_reply_of_engine`). `Machine/HistoryInduction.lean` supplies it: inside the induction from the
successor replay and the pending-call clause of the engine's prefix theorem, and at the four file
replies from the source (`ChildEntry.fileReplyCalls`). After the induction it exports
`childEngineCalls`, `step_run_of_source` and `step_reply`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Fields
namespace ChildCalls

/-- The gate half across a reply (`ChildCases.childFields_step_reply`). -/
theorem childGateCalls_step_reply {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (source : Extra.ChildSource s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ChildGateCalls u :=
  ChildCases.childGateCalls_step_reply inv mi source step

theorem childGateCalls_step_resume {h s w u es tid answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es) :
    ChildGateCalls u :=
  ChildCases.childGateCalls_step_resume inv mi step

theorem childGateCalls_step_schedule {h s w u es tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.schedule tid) = .next u es) :
    ChildGateCalls u :=
  ChildCases.childGateCalls_step_schedule inv mi step

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : ChildCalls s :=
  ProvableZdr.Gate.Proof.ChildCalls.boot loaded

/-- The field across a run decision, given the engine half at the target. -/
theorem step_run_of_engine {h s w u es inputs} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.run inputs) = .next u es) (engine : ChildEngineCalls u) :
    ChildCalls u :=
  ⟨Sub.SealSite.ChildGate.gateCallsRun inv src step, engine,
    ChildCases.childRseq_step_run inv src.machine step, ChildCases.childQuiet_step_run inv src.machine step⟩

theorem step_reply_of_engine {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (source : Extra.ChildSource s) (step : Engine.step P s (.reply answers) = .next u es)
    (engine : ChildEngineCalls u) :
    ChildCalls u :=
  ⟨childGateCalls_step_reply inv mi source step, engine,
    ChildCases.childRseq_step_reply inv mi source step, Sub.KfChild.engineQuiet_reply_step inv mi step⟩

theorem step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ChildCalls u :=
  ⟨childGateCalls_step_resume inv mi step, Extra.EngineReplay.callsAfterResume mi step,
    ChildCases.childRseq_step_resume inv mi step, ChildCases.childQuiet_step_resume inv mi step⟩

theorem step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    ChildCalls u :=
  ⟨childGateCalls_step_schedule inv mi step, Extra.EngineReplay.callsAfterSchedule mi step,
    ChildCases.childRseq_step_schedule inv mi step, ChildCases.childQuiet_step_schedule inv mi step⟩

theorem step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    ChildCalls u := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

theorem step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    ChildCalls u := mi.childCalls.of_network step

theorem step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    ChildCalls u := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
  contradiction

end ChildCalls
end Fields

end ProvableZdr.Gate.Proof
