import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecLayout
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecLimitRows

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases

theorem execveStopped : Stopped 59 := by
  intro h s w tid answers why inv src call pending turn nr failed
  have ids := ExecStop.droppedAt inv src call turn nr
  exact ExecStop.stoppedAt inv src call pending turn nr ids
    (ExecStop.layoutCoveredOf inv src call ids (fun _ => ExecStop.limitsAt inv src call turn nr)) failed

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
