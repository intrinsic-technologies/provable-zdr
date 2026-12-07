import ProvableZdr.Gate.Proof.Sub.ChildExec.PipeReaders

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.Pipes
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The selected exec has its exact stdio channels, filled input and empty output.
The sole descriptor supplier preserves PID 1's readable output end at each
unrelated reply or resume. -/
theorem pipeEvidence_from_fds (fds : Sub.Pid1OpenSites.Pid1FdsFrame)
    {tr : Trace} {idx : Nat} {q : Spec.Gate.Attempt} {a : Inputs} {run : ChildRun} {exec : Edge}
    {last : KernelState} {cursor sourceCursor : Cursor} {l : Loader.Launch} {r : Syscalls.Result}
    (inv : Invariant installed tr.edges last cursor)
    (attempt : (monAt installed tr.edges).attempts[idx]? = some q)
    (projection : childProjection tr q = some run) (actual : run.jointStart = some exec.after)
    (index : tr.edges[projectionExecIndex tr q run.tid]? = some exec)
    (hit : executed exec run.tid = true)
    (step : Engine.step P exec.before exec.decision = .next exec.after exec.events)
    (sourceInv : Invariant installed (tr.edges.take (projectionExecIndex tr q run.tid)) exec.before
      sourceCursor)
    (sourceMachine : MachineInv exec.before)
    (link : Contracts.Reply.LoadKeyLink tr)
    (load : loadKeys (received installed tr) = some (a.kw, a.keys, a.rest))
    (weights : weightsOf (received installed tr) = some (a.weights, a.reqs))
    (request : RequestPath a.keys idx 0 a.reqs a.req)
    (imageEvidence : ∃ ch prior t proc, CommittedImage r run.tid l ch prior t proc)
    (returned : Engine.completeSyscall P exec.before run.tid r = .next exec.after exec.events) :
    ExecPipeEvidence a run exec.after := by
  obtain ⟨setup,resumes,contents,sink⟩ := pipeSetup_of_frame fds
  exact pipeEvidence_of setup resumes contents sink inv attempt projection actual index hit step
    sourceInv sourceMachine link load weights request imageEvidence returned

end ProvableZdr.Gate.Proof.Sub.ChildExec.Pipes
