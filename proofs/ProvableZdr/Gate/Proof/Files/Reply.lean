import ProvableZdr.Gate.Proof.Files.Dispatch
import ProvableZdr.Gate.Proof.Files.Return
import ProvableZdr.Gate.Proof.Files.Caller

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- Dispatch and completion attached to the same observed reply, using the
actual filter verdict of the issuing task. -/
theorem reply_dispatch_of_allow {s u : KernelState} {answers es c tid}
    (allow : ∀ call : KernelData.PendingSyscall s.external tid, s.external.pendingSyscall? tid = some call →
      Engine.seccompVerdict s.external call = .allow)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = tid) :
    ∃ r, Syscalls.execute s.external (BitVec.ofNat 64 c.nr) c.args answers (Engine.cpuInfo P) = .ok r ∧
      Engine.completeSyscall P s tid r = .next u es := by
  have current : s.external.current = some tid := (actor_of_call observed).trans (congrArg some pid)
  cases pending : s.external.pendingSyscall? tid with
  | none => simp [Edge.call,current,pending] at observed
  | some call =>
    simp [Edge.call,current,pending] at observed
    subst c
    simp only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,
      ite_false,pending,Engine.replySyscall,allow call pending] at step
    cases ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
    | error stop => rw [ran] at step; cases stop <;> contradiction
    | ok r =>
      rw [ran] at step
      exact ⟨r,by simpa using ran,step⟩

/-- At an observed PID-1 reply the kernel dispatches the syscall recorded by the
edge, after checking that task's actual seccomp filters. -/
theorem pid1_dispatch {s u : KernelState} {answers es c}
    (process : Pid1ProcessFacts s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) :
    ∃ r, Syscalls.execute s.external (BitVec.ofNat 64 c.nr) c.args answers (Engine.cpuInfo P) = .ok r ∧
      Engine.completeSyscall P s pid1 r = .next u es := by
  exact reply_dispatch_of_allow (fun call _ => process.seccomp call) step observed pid

end ProvableZdr.Gate.Proof.Files
