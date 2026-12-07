import ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationRun
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationResume

/-! # The isolation step with the run and resume kinds supplied

`parentIsolation_step_of` (`Sub/PhaseWindows/ParentIsolationStep.lean`) with `OwnRunIsolation`
(`IsolationProof.ownRunIsolation`) and `ResumeIsolation` (`IsolationProof.resumeIsolation`)
discharged. Open: `Pid1ReplyIsolation` and `ChildReplyIsolation`. Inside
the induction: no `Machine.Invariant` in the closure. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationProof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem parentIsolation_step_replies (pid1Reply : Sub.PhaseWindows.Pid1ReplyIsolation)
    (childReply : Sub.PhaseWindows.ChildReplyIsolation) :
    ∀ {h s w d u es}, Invariant installed h s w → MachineInv s → PrefixData s.external →
      Sub.PhaseWindows.Pid1MmapArguments s.external → KernelFrame.ParentIsolation s.external → Engine.step P s d = .next u es →
      KernelFrame.ParentIsolation u.external :=
  Sub.PhaseWindows.parentIsolation_step_of ownRunIsolation pid1Reply childReply resumeIsolation

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationProof
