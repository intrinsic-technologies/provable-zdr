import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
import ProvableZdr.Gate.Proof.Machine.ProcessGroups

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Files.WriteActions.KernelKeeps

/-- The PID-1 row proof resolves this private name in the ProcessLimits module. -/
private theorem limit_choice (args target newRead) : Walk.Reads
    (Prlimit64.Choice.read args target newRead) :=
  KernelFrame.prlimit_choice_reads args target newRead

private theorem limit_body (child : Option Tid) (args : Prlimit64.Arguments) : StateAction child (Prlimit64.execute args) :=
  KernelFrame.prlimit_body (fun copied h => h.memory (.copy copied))
    (fun _ pid _ _ h => h.modifyProcess pid _ (fun _ => ⟨⟨rfl, rfl, id, id⟩, rfl, rfl⟩) (fun _ => rfl)) args

/-- A limit update survives a fault in the old-limit copy-out, with process membership intact. -/
theorem prlimit_completed {s u : KernelState} {tid raw answers r es child}
    (mi : MachineInv s) (old : Facts s.external child)
    (ran : Syscalls.execute s.external 302 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  apply HandlerResult.complete _ done_
  exact Handles.dispatch (handler := Handler.returning fun raw => growingStacks (Prlimit64.execute
    (Prlimit64.Arguments.decode raw))) (.of_machine mi old) rfl
    (Handles.returning (StateAction.growing (limit_body child _))) ran

end ProvableZdr.Gate.Proof.Procs
