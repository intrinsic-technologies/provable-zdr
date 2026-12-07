import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.Proof.Machine.Defs

/-! # Statement: a resume of PID 1 leaves the other signal rows

The premise of `GateLive.resume_quiet`, proved in `ResumeOthersProof.lean`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A resume of PID 1's blocked call keeps the signal row of every other task and of every group
other than init's. PID 1's blocked calls are the gate waits of its pipe writes, `pause`,
`connect` and `wait4`: their retries send at most PID 1's own `SIGPIPE`, wake waiters (their
phases, not their signal rows), and reap a zombie (removing its rows); a fatal exit of init's
group is refused. -/
def Pid1ResumeOthers : Prop :=
  ∀ {s u : KernelState} {es : List Event} {answers : List Syscalls.Answer}, MachineInv s →
    Engine.step P s (.resume pid1 answers) = .next u es →
    (∀ c t, c ≠ pid1 → u.external.task? c = some t →
      ∃ old, s.external.task? c = some old ∧ taskSignalView t = taskSignalView old) ∧
    (∀ pid p, pid ≠ .namespaceInit → u.external.process? pid = some p →
      ∃ old, s.external.process? pid = some old ∧ processSignalView p = processSignalView old)

end ProvableZdr.Gate.Proof.KfSigkill
