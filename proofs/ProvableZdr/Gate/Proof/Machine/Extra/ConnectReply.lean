import ProvableZdr.Gate.Proof.Machine.Extra.IoBlocked
import ProvableZdr.Gate.Proof.Machine.Extra.WaitInstall
import ProvableZdr.Gate.Proof.Machine.Extra.GrowthFormed

/-! PID 1's `connect` (42) reply. Through stack growth the handler changes only the socket table
(the call's socket becomes `.bound` or `.connecting`) and, when it blocks, PID 1's phase. The
handler's tables keep the stop facts of the source (`ConnectSocketChange.stop`: while PID 1 is in
its syscall no task waits on a connect), and the installed connect wait is
`ConnectBlockedOperands`. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- PID 1's connect, through stack growth `grown`: only the sockets, the clock and the task rows
change; the handler's socket table keeps the source's stop facts; and the call returns with the
rows unchanged, or blocks PID 1 on a wait with the other rows unchanged. -/
def ConnectReplyFrames : Prop :=
  ∀ {h s w answers r} (call : KernelData.PendingSyscall s.external pid1),
    Invariant installed h s w → MachineInv s → KernelStop h s → s.external.pendingSyscall? pid1 = some call →
    Engine.syscallNumber call.entry.context = 42 →
    Syscalls.execute s.external 42 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    ∃ grown, KernelFrame.Grows s.external grown ∧
      r.kernel = {grown with sockets := r.kernel.sockets, tasks := r.kernel.tasks, time := r.kernel.time} ∧
      KernelStop h (withReturnFiles s r.kernel) ∧
      ((∃ v, r.outcome = .returns v ∧ r.kernel.tasks = grown.tasks) ∨
       (r.outcome = .blocked ∧ ∃ wait,
          r.kernel.task? pid1 = some {call.task with phase := .blocked call.entry wait} ∧
          ∀ id, id ≠ pid1 → r.kernel.task? id = s.external.task? id))

/-- The wait PID 1's blocked connect installs: a connect wait on a retained description, valid,
on a socket that is not connected (it is `.connecting`). -/
def ConnectBlockedOperands : Prop :=
  ∀ {h s w answers r} (call : KernelData.PendingSyscall s.external pid1),
    Invariant installed h s w → MachineInv s → KernelStop h s → s.external.pendingSyscall? pid1 = some call →
    Engine.syscallNumber call.entry.context = 42 →
    Syscalls.execute s.external 42 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    r.outcome = .blocked →
    ∀ t wait, r.kernel.task? pid1 = some t → t.phase = .blocked call.entry wait →
      retainedFile r.kernel wait ∧
      (∀ sw, wait = .socket sw →
        r.kernel.sockets.socketWaitValid r.kernel.openFiles r.kernel.nextPidIdentity sw = true) ∧
      resetError r.kernel wait ∧ ∃ f, wait = .socket (.vsock (.connect f))

/-- The completed kernel of a blocked connect, in the shape `formed_after_growth_files` reads. -/
theorem connect_external {u k grown : KernelData}
    (kernel : u = {k with tasks := u.tasks, current := none})
    (shape : k = {grown with sockets := k.sockets, tasks := k.tasks, time := k.time}) :
    u = {grown with tasks := u.tasks, current := none, time := u.time, openFiles := k.openFiles,
                    sockets := k.sockets, pipes := k.pipes} := by
  cases u; cases k; cases grown
  simp only [KernelData.mk.injEq] at kernel shape ⊢
  simp_all

/-- PID 1's connect reply: a return through `return_files_step`, a block through
`formed_after_growth_files`. -/
theorem connect_reply {h s u w r answers es} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external) (target : MachineInv u)
    (frames : ConnectReplyFrames) (operands : ConnectBlockedOperands)
    (call : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some call)
    (number : Engine.syscallNumber call.entry.context = 42)
    (ran : Syscalls.execute s.external 42 (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨grown, growth, shape, seed, ⟨v, returned, tasks⟩ | ⟨out, wait, row, others⟩⟩ :=
    frames call inv mi stop pending number ran
  · have groups := congrArg KernelData.processes shape
    have spaces := congrArg KernelData.spaces shape
    have fs := congrArg KernelData.fileSystem shape
    have ident := congrArg KernelData.nextPidIdentity shape
    have host := congrArg (fun k => k.hostFacts.nestedPidNamespace) shape
    exact return_files_step stop mi noStart call returned growth
      ⟨tasks, groups, spaces, fs, rfl, rfl, rfl, ident, host⟩ seed done_
  · obtain ⟨updated, here, samePhase, sameRobust, sameProcess, _, samePending, rest, kernel, _⟩ :=
      blocked_completion out row target.childCalls.gate.noExec done_
    obtain ⟨retained, valid, reset, file, rfl⟩ := operands call inv mi stop pending number ran out _ wait row rfl
    have parent : ParentWaitArgs call.entry (.socket (.vsock (.connect file))) :=
      connect_reply_operands call mi.sockets number ran out row rfl
    have identR := congrArg KernelData.nextPidIdentity shape
    have identG := congrArg KernelData.nextPidIdentity (CopyGrowth.kernel_after_growth growth)
    exact formed_after_growth_files (k := r.kernel) stop seed call updated samePhase retained valid reset trivial
      (fun ne => (ne rfl).elim) (fun _ => parent) sameRobust sameProcess samePending growth
      (connect_external kernel shape) (identR.trans identG) here (fun id ne => (rest id ne).trans (others id ne))

end ProvableZdr.Gate.Proof.Extra.KernelStop
