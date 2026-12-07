import ProvableZdr.Gate.Proof.Sub.ChildExec.GateWriteReturns
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Files.Reply
import ProvableZdr.Gate.Proof.Files.PrivateReturn
import ProvableZdr.Gate.Contracts.Attempt.Wait

/-! # `GateWriteReturns` from two named facts

`Sub.ChildExec.GateWriteReturns` from G1 `ChildCallQuiet` and G2 `WriteOneKeepsQuiet`, which are
open; the writer leaf takes both as explicit hypotheses.

On the reply edge the engine runs `replySyscall`: the caller has no seccomp filter
(`MachineInv.seccomp`), so the handler of the recorded call runs (`Files.reply_dispatch_of_allow`)
and `completeSyscall` resumes the caller in user mode with RAX = 1. What can still change the
recorded result is the return-time `deliverSignals`: every disposition is `SIG_DFL` or `SIG_IGN`
(`MachineInv.defaultActions`), so a non-ignored pending signal takes its default fatal action,
`Exit.fatal` moves the caller to `.exiting`, and `Edge.call` records `none`. With no signal pending
the delivery is the identity on the machine and on the caller's phase, and the rseq return of an
unregistered caller (`KernelFrame.handler_unregistered`) only clears its flags, so `c.result = some 1`.

The two facts below are exactly what is missing:
- `ChildCallQuiet` (G1): the selected gate copy at a pending call has no signal pending. True on
  every reached state: a gate copy runs with mask 0 and default dispositions, the only signal sent to
  it is PID 1's `kill(pid, 9)`, which takes `SendSignal.Delivery.fatal` and commits the group exit
  at send (no queued entry), and every way back into user mode (`schedule` of a parked or
  interrupted task, the startup reply, every syscall return) drains its queue. Between issue and
  reply nothing else can queue for it: `schedule` and `resume` are refused while it is in `.syscall`,
  `trigger` needs a timerfd (`MachineInv.timers`), `network` an IPv4 socket (`MachineInv.sockets`),
  and `reapExternal` sends nothing. It is the gate-copy counterpart of `ChildCalls.quiet`
  (`EngineQuiet`), a forward fact of the pre-exec child.
- `WriteOneKeepsQuiet` (G2): a `write` whose handler returns 1 queues no signal for its caller. In
  the model `SIGPIPE` is sent only with nothing written (`Pipe.writePass` first pass with no reader
  returns `EPIPE`; `Stream.brokenPipe` sends only for `completed = 0`) and `SIGXFSZ` only with
  `EFBIG` (`Transfer.failAtFileSizeLimit`). A handler frame of the write dispatch.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ClaimsKCopy
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof.Sub.ChildExec

/-- `Contracts.Attempt.complete_returns` with `callValue_resumed`, for any caller: a returned value
is the recorded value when the caller has no signal pending and no rseq registration. -/
theorem callValue_of_quiet_return {s u : KernelState} {r : Syscalls.Result} {es : List Event}
    {tid : Tid} {value : BitVec 64}
    (out : r.outcome = .returns value)
    (quiet : ∀ t, r.kernel.task? tid = some t → t.signalPending = false)
    (unregistered : ∀ t, r.kernel.task? tid = some t → t.rseq = none)
    (done : Engine.completeSyscall P s tid r = .next u es) :
    Contracts.Attempt.callValue u tid = some value := by
  unfold Engine.completeSyscall Rseq.guardTransition at done
  split at done
  case isFalse => cases done
  simp only [out] at done
  split at done
  · exact absurd done LinuxLemmas.gap_ite_ne_next
  · cases p : r.kernel.pendingSyscall? tid with
    | none => simp [p] at done
    | some caller =>
      simp only [p] at done
      obtain ⟨found, _, _⟩ := Contracts.Attempt.ref_task caller
      have present : (Engine.resumeSyscall {s with external := r.kernel} caller
          (Engine.returnFromSyscall caller.entry value)).external.task? tid =
            some {caller.task with phase := .user} := by
        simp [Engine.resumeSyscall, LinuxUserProofs.task?_setTask]
      have calm : ({caller.task with phase := .user} : Task).signalPending = false :=
        quiet caller.task found
      have bare : ({caller.task with phase := .user} : Task).rseq = none :=
        unregistered caller.task found
      have reduced : Rseq.onUserReturn tid (.next (Engine.resumeSyscall {s with external := r.kernel}
          caller (Engine.returnFromSyscall caller.entry value)) r.events) = .next u es := by
        unfold Engine.deliverSignals at done
        simp only [present, calm, Bool.false_eq_true, ite_false] at done
        exact done
      have kernel := Files.unregistered_user_return present bare reduced
      simp only [Rseq.onUserReturn] at reduced
      cases check : Rseq.refreshIfNotified (Engine.resumeSyscall {s with external := r.kernel}
          caller (Engine.returnFromSyscall caller.entry value)).external tid with
      | error stop => rw [check] at reduced; cases stop <;> contradiction
      | ok ext =>
        rw [check] at reduced
        cases reduced
        have rax : (Machine.ThreadContext.capture {(Engine.resumeSyscall {s with external := r.kernel}
            caller (Engine.returnFromSyscall caller.entry value)) with external := ext}).get .rax =
              value := by
          show (Engine.returnFromSyscall caller.entry value).get .rax = value
          exact Contracts.Attempt.complete_rax _ _
        have row : ∃ t : Task, ext.task? tid = some t ∧ t.phase = .user := by
          rcases kernel with same | cleared
          · exact ⟨_, (congrArg (·.task? tid) same).trans present, rfl⟩
          · refine ⟨Rseq.clear {caller.task with phase := .user}, ?_, rfl⟩
            have eq := congrArg (·.task? tid) cleared
            simp only at eq
            rw [eq, task?_modifyTask]
            simp [present]
        obtain ⟨t, at_, user⟩ := row
        unfold Contracts.Attempt.callValue
        simp only [at_, Option.bind_eq_bind, Option.bind_some, user]
        exact congrArg some rax

end ProvableZdr.Gate.Proof.Sub.ChildExec.ClaimsKCopy
