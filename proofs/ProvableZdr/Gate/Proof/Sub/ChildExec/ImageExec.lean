import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageTrace

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation

/-- The projection's successful exec supplies its actual pending call,
fork words, ordered credential drops and five measured limit pairs. -/
theorem ordered_of_executed {h w tid e} (inv : Invariant installed h e.before w)
    (hit : executed e tid = true) : OrderedDropsAtExec h e.before tid ∧ LimitRowsAtExec h e.before tid := by
  obtain ⟨s,d,u,es⟩ := e
  cases d <;> try contradiction
  case reply answers =>
    have src := inv.sourceFacts
    obtain ⟨call,_,nr,_⟩ := pending_at_exec src.machine hit
    exact ImageHistory.ordered_at_exec inv src
      (ForkWordSrc.of_row (Sub.Kept.configSpill_at_fork Pid1Prov.outputSpill))
      (ForkWordSrc.of_row (Sub.Kept.engineWord_at_fork Pid1Prov.outputSpill)) call nr

end ProvableZdr.Gate.Proof.Sub.ChildExec
