import ProvableZdr.Gate.Proof.Sub.KfSigkill.DflHandler
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # `SigkillDfl` across every accepted step

**Target 3** (`sigkillDfl_step : SigkillDflStep`). The split is the one of
`Sub/MTruncate/InitSignals.lean` (`reply` and `step`):

* a schedule, a clone start and a syscall completion keep every group row
  (`ScheduleRows.Kept`); an exit stage and a child's `exit_group` keep every surviving row's
  table (`Departs.groups`);
* a pending call's handler: `sigkillDfl_handler`;
* a run edits only memory, tasks and group-exit marks (`RunEdits`); a network event touches no
  process; a resume is a gate wait (`RetryWalk.preserve`);
* `trigger` and `reapExternal` are not accepted from a source with `MachineInv`
  (`KernelFrame.accepted`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A reply step: a completed call, an exit stage or a clone start. -/
theorem sigkillDfl_reply {s u answers es} (mi : MachineInv s) (old : SigkillDfl s.external)
    (step : Engine.step P s (.reply answers) = .next u es) : SigkillDfl u.external := by
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran done_ allowed kept ready noRestore init common fork openRows
      ordinaryStorage devices metadata writerSettings stored timers exec exitGroup after =>
    exact Dfl.Keeps.of_rows after.rows (sigkillDfl_handler mi old call ran)
  | start current found phase ran done_ stores noStore started tasks groups stored timers rows =>
    exact Dfl.Keeps.of_rows rows old
  | exit r current found phase ran done_ stage release notify stored timers outcome after =>
    exact Dfl.Keeps.of_rows after.rows (Dfl.Keeps.departs stage old)

/-- **Target 3.** Every accepted step from a source with `MachineInv` keeps SIGKILL at its
default disposition in every group. -/
theorem sigkillDfl_step : SigkillDflStep := by
  intro h s w d u es _ mi old step
  cases d with
  | run i => exact Dfl.Keeps.runEdits (KernelFrame.run_edits mi step) old
  | schedule tid => exact Dfl.Keeps.of_rows (KernelFrame.schedule mi step).rows old
  | resume tid a => exact Sub.KfFields.RetryWalk.preserve (F := SigkillDfl) mi old step
  | network id ev => exact Dfl.Keeps.network step old
  | reply a => exact sigkillDfl_reply mi old step
  | trigger _ _ => exact (show False from KernelFrame.accepted mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal _ => exact (show False from KernelFrame.accepted mi step).elim

end ProvableZdr.Gate.Proof.KfSigkill
