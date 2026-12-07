import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRowsCombined
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationReply
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationReplyArgs
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationWired
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExecRead

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Sub.ExecIsolation.IsolationProof

/-- The single induction supplies the source facts and the isolation carried from the previous edge. -/
theorem parentIsolation_step {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (old : KernelFrame.ParentIsolation s.external)
    (step : Engine.step P s d = .next u es) : KernelFrame.ParentIsolation u.external :=
  parentIsolation_step_replies pid1ReplyIsolation
    (Sub.CatalogFrames.PageRows.childReplyIsolation_of_exec_exitGroup
      (@ChildExecRead.execve_rowIso) (@ChildExitRead.exitGroup_rowIso))
    inv src.machine (src.extra.prefixData src.machine) (pid1MmapArguments_of_source inv src) old step

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
