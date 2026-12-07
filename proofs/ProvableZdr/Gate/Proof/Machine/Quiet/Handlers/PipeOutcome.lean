import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeDrainFrame
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWriteObservation
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWriteResume
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStopSource
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkHeldSrc
import ProvableZdr.Gate.Proof.Pid1Prov.Wait4Selector
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildOutcome
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser

/-- A surviving pipe is emptied only by a positively observed read of its own open description. -/
theorem pipeDrain : Sub.PhaseWindows.PipeDrain := by
  intro h w e id inv step before after held
  have src := inv.sourceFacts
  have post := InvariantExtra.stop_step_from_source Pid1Prov.wait4NotAnyAtIssue inv src (MachineInv.step inv src.machine step) step
  exact PipeReadDrain.step inv src Engine.prefixConfined post.files step id before after held

/-- Both a fresh write and a retry reporting one byte leave that byte in the selected pipe. -/
theorem writeFills_of (bodies : Sub.IoRetry.BodyFrames) (frame : Sub.Pid1OpenSites.Pid1FdsFrame) :
    Sub.PhaseWindows.WriteFills := by
  rintro h w ⟨s,d,u,es⟩ inv step c opened id seen nr count file target result
  have src := inv.sourceFacts
  cases d with
  | reply answers =>
    exact PipeWriteQueue.reply_fills src.machine (ReadTail.PipeBuffersValid.of_source inv src)
      step seen nr file target result
  | resume tid answers =>
    exact PipeWriteQueue.resume_fills bodies frame inv src Engine.prefixConfined step seen nr count file target result
  | _ => cases seen

end ProvableZdr.Gate.Proof.Quiet.Handlers
