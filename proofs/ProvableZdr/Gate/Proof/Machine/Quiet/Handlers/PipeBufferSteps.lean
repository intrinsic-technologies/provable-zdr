import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferValidity
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWalk
import ProvableZdr.Gate.Proof.Machine.Quiet.TtySteps
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRun
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.ReadTail.PipeBuffersValid
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

private theorem loadInit {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    PipeBuffersValid s.external := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  intro id q found
  change none = some q at found
  contradiction

/-- The init loader starts the gate with no pipe buffers. -/
theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : PipeBuffersValid s.external := by
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe, Except.toOption] at loaded
  | ok image =>
    simp only [exe, Except.toOption] at loaded
    exact loadInit loaded

theorem of_sub {k u : KernelData} (sub : Quiet.Handlers.PipesSub k u) (valid : PipeBuffersValid k) :
    PipeBuffersValid u := by
  intro id p found
  simp only [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?] at found
  exact valid id p (by simpa only [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?] using sub id p found)

/-- Run and schedule preserve the full pipe table under the source machine invariant. -/
theorem run {s u : KernelState} {i es} (mi : MachineInv s) (step : Engine.step P s (.run i) = .next u es)
    (valid : PipeBuffersValid s.external) : PipeBuffersValid u.external :=
  valid.congr (Sub.KfFields.SinkRun.run_pipes mi step)

theorem schedule {s u : KernelState} {tid es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) (valid : PipeBuffersValid s.external) :
    PipeBuffersValid u.external :=
  valid.congr (Sub.KfFields.SinkRun.schedule_pipes mi step)

theorem network {s u : KernelState} {sock event es}
    (step : Engine.step P s (.network sock event) = .next u es) (valid : PipeBuffersValid s.external) :
    PipeBuffersValid u.external :=
  valid.congr (Quiet.network_frame step).2

theorem trigger {s u : KernelState} {file answers es}
    (step : Engine.step P s (.trigger file answers) = .next u es) (valid : PipeBuffersValid s.external) :
    PipeBuffersValid u.external :=
  valid.congr (Quiet.trigger_frame step).2

theorem reapExternal {s u : KernelState} {pid es}
    (step : Engine.step P s (.reapExternal pid) = .next u es) (valid : PipeBuffersValid s.external) :
    PipeBuffersValid u.external :=
  valid.congr (Quiet.reapExternal_frame step).2.1

end ProvableZdr.Gate.Proof.ReadTail.PipeBuffersValid
