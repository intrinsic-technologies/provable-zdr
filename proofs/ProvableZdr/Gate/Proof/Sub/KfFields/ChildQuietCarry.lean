import ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuietRun
import ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuietSchedule
import ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuietResume
import ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuietReply
import ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuietBlocked
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # `GateChildQuiet`

`GateCalm` holds at boot (PID 1 is the only task) and every accepted decision keeps it from the
source facts alone (`ChildQuiet{Run,Schedule,Resume,Reply}.lean`), so it is carried
(`SourceFacts.carried`). Its projection is `GateChildQuiet`
(`Machine/Extra/EngineReplay/SwitchGate.lean`), a premise of `AdvanceSchedule`. No module here
imports `Machine.Invariant` or `Machine.PendingFork`. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof ProvableZdr.Gate.Proof.Sub.KfChild

/-- At boot only PID 1 runs. -/
theorem gateCalm_boot {b s} (loaded : sBoot installed gateElf b = some s) : GateCalm s := by
  intro q gate t p found
  have member := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  exact (gate.1 (by simpa using (ProcessDomain.boot loaded).task q member)).elim

/-- Every accepted decision keeps `GateCalm`. -/
theorem gateCalm_step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : GateCalm s) (step : Engine.step P s d = .next u es) : GateCalm u := by
  cases d with
  | schedule t => exact gateCalm_schedule inv src old step
  | run i => exact gateCalm_run inv src old step
  | reply answers =>
    exact gateCalm_reply_of (fun inv src call child gate ran blocked =>
      gate_blocked_calm inv src call child gate ran blocked) inv src old step
  | resume tid answers => exact gateCalm_resume inv src old step
  | trigger id answers => exact gateCalm_trigger inv src old step
  | network id ev => exact gateCalm_network inv src old step
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact gateCalm_reapExternal inv src old step

/-- `GateCalm`, carried: at every reached source the gate rows are calm. -/
theorem gateCalm {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : GateCalm s :=
  SourceFacts.carried (X := fun _ s => GateCalm s) (fun _ loaded => gateCalm_boot loaded)
    (fun inv facts old step => gateCalm_step inv facts old step) inv src

/-- `GateChildQuiet` (premise of `AdvanceSchedule`). -/
theorem gateChildQuiet : Extra.EngineReplay.GateChildQuiet :=
  gateChildQuiet_of (fun inv src => gateCalm inv src)

end ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuiet
