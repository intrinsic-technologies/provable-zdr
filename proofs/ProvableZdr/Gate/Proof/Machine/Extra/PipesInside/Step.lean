import ProvableZdr.Gate.Proof.Machine.Extra.PipesInside.Rows
import ProvableZdr.Gate.Proof.Machine.Extra

/-! # `PipesInside` across one accepted edge

No pipe of the joint system has a read end held outside the model. The
gate boots with no pipes (`PipesInside.boot`), and each decision keeps the fact
(`PipesInside.step`, from the source `MachineInv` alone). `pipesInside_step` is the one-edge form
that `InvariantExtra.pipesInside` uses. -/

namespace ProvableZdr.Gate.Proof.Extra
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace PipesInside

/-- Run and schedule keep the pipe table under the source machine invariant. -/
theorem run {s u : KernelState} {i es} (mi : MachineInv s) (step : Engine.step P s (.run i) = .next u es)
    (inside : PipesInside s.external) : PipesInside u.external :=
  inside.congr (Sub.KfFields.SinkRun.run_pipes mi step)

theorem schedule {s u : KernelState} {tid es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) (inside : PipesInside s.external) :
    PipesInside u.external :=
  inside.congr (Sub.KfFields.SinkRun.schedule_pipes mi step)

theorem network {s u : KernelState} {sock event es}
    (step : Engine.step P s (.network sock event) = .next u es) (inside : PipesInside s.external) :
    PipesInside u.external :=
  inside.congr (Quiet.network_frame step).2

theorem trigger {s u : KernelState} {file answers es}
    (step : Engine.step P s (.trigger file answers) = .next u es) (inside : PipesInside s.external) :
    PipesInside u.external :=
  inside.congr (Quiet.trigger_frame step).2

theorem reapExternal {s u : KernelState} {pid es}
    (step : Engine.step P s (.reapExternal pid) = .next u es) (inside : PipesInside s.external) :
    PipesInside u.external :=
  inside.congr (Quiet.reapExternal_frame step).2.1

/-- Every gate decision keeps the fact. -/
theorem step {s u : KernelState} {d es} (mi : MachineInv s)
    (ran : Engine.step P s d = .next u es) (inside : PipesInside s.external) :
    PipesInside u.external := by
  cases d with
  | run _ => exact PipesInside.run mi ran inside
  | schedule _ => exact PipesInside.schedule mi ran inside
  | reply _ => exact PipesInside.reply mi ran inside
  | resume _ _ => exact PipesInside.resume mi ran inside
  | network _ _ => exact PipesInside.network ran inside
  | trigger _ _ => exact PipesInside.trigger ran inside
  | externalPipeEnd _ => external_pipe_end
  | reapExternal _ => exact PipesInside.reapExternal ran inside

end PipesInside

/-- One accepted edge keeps `PipesInside`. -/
theorem pipesInside_step {h s w d u es} (old : PipesInside s.external) (_inv : Invariant installed h s w)
    (src : SourceFacts h s) (accepted : Engine.step P s d = .next u es) : PipesInside u.external :=
  PipesInside.step src.machine accepted old

end ProvableZdr.Gate.Proof.Extra
