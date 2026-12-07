import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReporterFd

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack ChildExecPath SealSite.ChildGate CallSetup

/-- The selected pre-exec child has all physical operands for its next instruction. -/
theorem preExecOperands {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    PreExecRunOperands h s := by
  apply preExecRunOperands_of_reporter inv src forkSpill forkEngine
    ExecIsolation.CompleteNoGrowthProof.execNoGrowth outsideKept
  intro tid pre f tail p j other owner gate cut birth live walk _
  rcases reporterState_of_walk inv src other cut birth live walk with away | ⟨_,⟨frame,saved⟩,_⟩
  · rcases away owner.task (TaskAt.lookup owner.toTaskAt) with engine | ⟨_,exit⟩
    · exact (gate engine).elim
    · exact (nomatch (Procs.user_of_isUser owner.user).symm.trans exit)
  · exact ⟨frame.memory,frame.cpu,frame.stack _ (resume_live owner),
      {saved with reporterFd := reporterFd_of_walk inv src other cut birth walk},
      fun _ => frame.session _ (resume_live owner)⟩

/-- Every accepted non-parent instruction belongs to an existing child-track step case. -/
theorem childRunCase {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (child : ¬ Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    StepCase h s u es (.run i) := by
  cases cur : s.external.current with
  | none => simp [Engine.step,cur] at step
  | some tid =>
    cases user : s.external.userExecution? tid with
    | none => simp [Engine.step,cur,user] at step
    | some owner =>
      have other : tid ≠ pid1 := fun same => child (run_selected (cur.trans (congrArg some same)) step)
      by_cases engine : childExecutable s tid = some 4
      · exact .engineRun i owner other engine
      · obtain ⟨image,ready,operands⟩ := preExecOperands inv src other owner engine
        exact .prepared i owner other user engine image (ready i) operands

end ProvableZdr.Gate.Proof.Sub.ChildSetup
