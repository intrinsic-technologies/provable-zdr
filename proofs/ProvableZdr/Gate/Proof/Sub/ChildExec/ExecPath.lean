import ProvableZdr.Gate.Proof.Machine.Extra.ChildPathProgress
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.CompleteNoGrowth
import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageParts
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.OutsideFrame
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyTaskFrame
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitFrame
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecFrame
import ProvableZdr.Gate.Proof.Sub.Kept.ConfigWords
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The pending exec belongs to the live child whose setup walk preserved the fork's path. -/
theorem pathState_at_exec {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 59) : Sub.ChildExecPath.PathState s tid := by
  obtain ⟨pre, f, tail, p, cut, birth, live, walk⟩ :=
    Sub.ChildExecPath.pending_walk inv src.machine src.extra.childTrack other call nr
  have kept : Sub.ChildExecPath.PathState.OutsideKept :=
    Sub.ExecIsolation.OutsideFrame.outsideKept_of ReplyFrames.replyTaskFrame_closed ExitFrames.exitFrame
  rcases Sub.ChildExecPath.PathState.live_setup_path inv src other
      (Sub.Kept.configSpill_at_fork Pid1Prov.outputSpill)
      (Sub.Kept.engineWord_at_fork Pid1Prov.outputSpill)
      (Sub.ExecIsolation.ExecReplyPathProof.execReplyPath_of Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth)
      kept cut birth live walk with outside | path
  · exact (Sub.ExecIsolation.OutsideFrame.pending_inside src.machine other call nr outside).elim
  · exact path

/-- A child exec copies the measured engine pathname, including after a stack-growth retry. -/
theorem execPath : Sub.ExecIsolation.ExecPath := by
  intro h s w tid call inv mi other _ nr
  have saved := (pathState_at_exec inv inv.sourceFacts other call nr).saved mi other call nr
  obtain ⟨S, start, grow, literal⟩ :=
    Sub.ChildExecPath.stable_of_pending mi other call (saved.address call) saved.1
  refine ⟨S, start, grow, ?_⟩
  intro k hk space allocation path found copied
  exact (literal k hk space allocation path found copied).trans (by decide)

/-- Ordinary replies and exits frame the child image, and a committed exec installs the engine. -/
theorem imageStepFrame : ImageStepFrame :=
  ImageParts.imageStepFrame_of_parts ReplyFrames.replyTaskFrame_closed ExitFrames.exitFrame
    (Sub.ExecIsolation.execFrame execPath)

end ProvableZdr.Gate.Proof.Sub.ChildExec
