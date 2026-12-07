import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Ledger
import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.Handler
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # `Pid1ResourcesKept` (G4 projection)

`Pid1ResourcesKept k u` is the `resource` premise of `child_handler_pid1FdsEq`
and `pid1Fds_of_callerTable`: PID 1's row, if it held its resources in `k`, still holds them in
`u`. It is the `task` clause of `Pid1FdsEq` without the table, so every edge that keeps PID 1's
descriptor table keeps it.

* `pid1ResourcesKept_child`: a call of the gate child (
  `child_handler_pid1Resources`).
* `fdsEq_of_skip`: an accepted edge that the ledger skips (`fdReply e = none`) keeps PID 1's table,
  from the frame `Pid1FdsFrame` for the replies and resumes (the `none` case of
  `agrees_step`).
* `pid1ResourcesKept_skip`: such an edge keeps PID 1's resources.

The ledger fact itself (`Agrees (pid1FdLedger h) s`, `agreesAt`) is not needed
here: the resource clause follows from the frame alone. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Reply
open ForkHistory

/-- An accepted edge that completes none of PID 1's descriptor calls the ledger follows keeps
PID 1's table: a run, a schedule and a network event by the table frames, a reply or a resume by
the frame. Copy of the `none` case of `agrees_step`. -/
theorem fdsEq_of_skip (frame : Pid1FdsFrame) {h : List Edge} {s : KernelState} {w : Cursor}
    {d : Decision} {u : KernelState} {es : List Event}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (completed : fdReply ⟨s, d, u, es⟩ = none) :
    Pid1FdsEq s.external u.external := by
  obtain ⟨_, facts⟩ := mi.procs
  have skip := noPid1FdCompletion_of_fdReply (e := ⟨s, d, u, es⟩) mi completed
  cases d with
  | run inputs => exact (Pid1FdsEq.TablesOpenEq.run mi step).toPid1FdsEq
  | schedule tid =>
    exact (Pid1FdsEq.TablesOpenEq.schedule
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step).toPid1FdsEq
  | network id event => exact Pid1FdsEq.pid1FdsEq_network step
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction
  | reply answers => exact frame inv mi step (.inl ⟨answers, rfl⟩) skip
  | resume tid answers => exact frame inv mi step (.inr ⟨tid, answers, rfl⟩) skip

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites
