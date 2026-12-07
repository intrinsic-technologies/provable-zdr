import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSigExec
import ProvableZdr.Gate.Proof.Files.WeightsWriteTasks
import ProvableZdr.Gate.Proof.Machine.Carried

/-! **G5.** The namespace-init process has an empty signal table at every source, as one carried
fact (`SourceFacts.carried`): boot installs init with no signal action
(`Files.weights_boot_signal_actions`), and every engine step keeps the table.

The step splits on the decision (`KernelFrame.accepted`, `KernelFrame.reply`):

* a schedule, a clone start and a syscall completion keep every group row
  (`ScheduleRows.Kept`); an exit stage and a child's `exit_group` keep every surviving row's
  table (`Departs.groups`); fork leaves init's row alone (`ForkRows.Frame.initGroup`);
* a run edits only memory, tasks and group-exit marks (`RunEdits`); a network event touches no
  process; a resume is a gate wait (`RetryWalk.preserve`);
* a pending call's handler: `InitSigCalls` (PID 1 and the children), `InitSigExec` (a child's
  `execve`, which rewrites only the child's own row).

The module stays below `Machine.Invariant`, so a step inside the induction can call `carried`;
the form from `inv` alone is in `InitSignalsInv`. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.InitSig
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- **G5, carried.** Init's signal table is empty at the source of every edge. -/
theorem carried {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : InitSignalsEmpty s :=
  SourceFacts.carried (X := fun _ s => InitSignalsEmpty s) (fun ok loaded => boot ok loaded)
    (fun source facts old accepted => step source facts.machine old accepted) inv src

end ProvableZdr.Gate.Proof.Sub.MTruncate.InitSig
