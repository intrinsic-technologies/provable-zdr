import ProvableZdr.Gate.Proof.Sub.ChildExec.Route
import ProvableZdr.Gate.Contracts.Launch.ChildOutcome

/-!
# The gate child's status write keeps its return

The writer leaf (`GateContract.marker_excludes_exec.writer`) needs every edge that puts the
marker byte into the status pipe to be the child's `markerWritten` observation.
`preExecObservation` binds the call's result, so the byte's provenance is not enough: the
completion of the child's one-byte write must keep `c.result = some 1`, which fails only if the
caller ends the edge exiting. PipeGrowth (a) gives the write and its handler
outcome; this claim gives the result for a non-PID-1 caller without the engine image.

Why it is expected to hold: `Engine.schedule` rejects a switch away from a current task whose
phase is `.syscall`, so PID 1 cannot run (and so cannot `kill`) between the run edge that
issues the write and its reply; a kill queued earlier is handled when the child is scheduled
back in (`schedule` → `deliverSignals`), which under default dispositions leaves no pending
signal or an exiting task that cannot run; a write that returns 1 raises no `SIGPIPE`.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser

/-- The handler of the call, run by the dispatch on the reply edge's source kernel, returns 1
in RAX (the form of `KernelFrame.model_writer_completion`). The PipeGrowth (a)
returns-1 clause has not been published in Lean yet; it is to be this form. -/
def WriteReturnsOne (s : KernelState) (answers : List Syscalls.Answer) (c : Call) : Prop :=
  ∃ r : Syscalls.Result,
    Syscalls.execute s.external (BitVec.ofNat 64 c.nr) c.args answers (Engine.cpuInfo P) = .ok r ∧
      r.outcome = .returns 1

end ProvableZdr.Gate.Proof.Sub.ChildExec
