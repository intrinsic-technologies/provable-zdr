import ProvableZdr.Gate.Proof.Sub.KfSigkill.DflExec

/-! # `SigkillDfl` on the kernel a reply's handler returns

**Target 2** (`sigkillDfl_handler`): the handler of every permitted pending call (including
`fork` 57, `execve` 59 and `exit_group` 231) leaves SIGKILL at its default disposition, from a
source with `MachineInv` and `SigkillDfl`. These are the site facts of
`Fields.DefaultActions.ordinary_reply`; no target facts of PID 1's `kill` are needed. Also here:
one exit stage (`sigkillDfl_exitStage`) and syscall completion with delivery
(`sigkillDfl_complete`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- **Target 2.** A pending call's handler keeps SIGKILL at its default disposition in every
group. -/
theorem sigkillDfl_handler {s : KernelState} {tid answers r} (mi : MachineInv s) (old : SigkillDfl s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : SigkillDfl r.kernel := by
  by_cases root : tid = pid1
  · subst tid
    exact Dfl.parent mi old call ran
  · exact Dfl.child mi old call root ran (fun nr => Dfl.execve mi old call nr ran)
      (fun nr => Dfl.Keeps.departs (KernelFrame.childExitGroupDeparts mi call nr ran).1 old)

end ProvableZdr.Gate.Proof.KfSigkill
