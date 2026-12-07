import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsExit
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsExitGroup
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.HiddenParentFrame
import ProvableZdr.Gate.Proof.Sub.KfFields.ParentRaw
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept

/-!
# PID 1's exact phase across a child's kernel work (`ChildRowsPhase`)

`childRowsPhase_of` proves `ChildRowsPhase` (`Sub/PhaseWindows/HiddenParentFrame.lean`) from
namespace init's empty signal table (`initEmpty`, the text of the premise in
`Sub/MTruncate/Routed.lean`) and two narrower claims:

* handler rows: the ordinary rows and `execve` keep PID 1's phase exactly (
  `ParentRaw.ordinary`, `ParentRaw.execve`); the I/O rows and `exit_group` are `ChildIoExitPhase`
  (explicit premise). The child context comes from Receive's handler census
  (`childReplyHandler_keep`, private, by its private name) for every child call;
* the exit-stage row is `exit_row` (`ChildRowsExit.lean`);
* the retry row is `ChildRetryPhase` (explicit premise).

Why the I/O rows are factored out: the I/O walk (`FileIO.dispatch`) is stated over
`RetryWalk.BodyProperty`, whose `fatal` and `reap` hooks are universal over the group members and
the reaped process, so no property holding PID 1's exact phase is an instance; it yields only
`WaitBack` (`ParentRaw.io`).
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Explicit premise (I/O and `exit_group` rows): a child's `read`,
`write`,
`readv`, `writev` or `exit_group` keeps PID 1's phase exactly. Why true: these handlers write
only the caller's row, its group (a fatal `SIGPIPE` starts the exit of the caller's own group,
never namespace init's) and pipe/socket state; the only reap is the auto-reap of the exiting
child, excluded by namespace init's empty signal table. -/
def ChildIoExitPhase : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {answers : List Syscalls.Answer} {t : Tid}
    {r : Syscalls.Result} {call : KernelData.PendingSyscall s.external t},
    Invariant installed h s w → MachineInv s → t ≠ pid1 →
    (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20,231] →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    Pid1PhaseSame s.external r.kernel

/-- Explicit premise (I/O rows): a child's `read`, `write`, `readv`
or
`writev` keeps PID 1's phase exactly. `childIoExitPhase_of` adds `exit_group` (`exit_group_exact`). -/
def ChildIoPhase : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {answers : List Syscalls.Answer} {t : Tid}
    {r : Syscalls.Result} {call : KernelData.PendingSyscall s.external t},
    Invariant installed h s w → MachineInv s → t ≠ pid1 →
    (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20] →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    Pid1PhaseSame s.external r.kernel

/-- `ChildIoExitPhase` from the I/O rows: `exit_group` is `exit_group_exact`. -/
theorem childIoExitPhase_of
    (initEmpty : ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
      Sub.MTruncate.Survive.InitActionsEmpty s.external)
    (io : ChildIoPhase) : ChildIoExitPhase := by
  intro h s w answers t r call inv mi child number ran
  have split : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20] ∨
      (Engine.syscallNumber call.entry.context).toNat = 231 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at number ⊢
    omega
  rcases split with rows | exit
  · exact io inv mi child rows ran
  · exact exit_group_exact inv mi (initEmpty inv) call (BitVec.eq_of_toNat_eq exit) ran

/-- Explicit premise (retry row): the retry of a child's blocked
call keeps PID
1's phase exactly. It is `ChildRowsPhase.retry`. Why true: a retry runs the child's pipe, vsock,
sleep or pause continuation (a child never waits in `wait4`), with the same writes as the
I/O rows. -/
def ChildRetryPhase : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {tid : Tid}
    {answers : List Syscalls.Answer} {es : List Event},
    Invariant installed h s w → MachineInv s → tid ≠ pid1 →
    Engine.step P s (.resume tid answers) = .next u es → Pid1PhaseSame s.external u.external

/-- Every child call keeps the child context (Receive's census, `childReplyHandler_keep`). -/
theorem handler_ctx {s : KernelState} {t answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t) (child : t ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Receive.ChildCtx r.kernel := by
  have hc := childCtx_of_mi mi (fun now => child (Option.some.inj (call.selected.symm.trans now)))
  exact ((privconst% ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
    ProvableZdr.Gate.Proof.Receive.childReplyHandler_keep) mi hc call child ran).1.ctx hc

/-- `ChildRowsPhase` from namespace init's empty signal table and the two remaining claims. -/
theorem childRowsPhase_of
    (initEmpty : ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
      Sub.MTruncate.Survive.InitActionsEmpty s.external)
    (ioExit : ChildIoExitPhase) (retry : ChildRetryPhase) : ChildRowsPhase where
  handler := by
    intro h s w answers t r call inv mi child _pending ran
    refine ⟨?_, handler_ctx mi call child ran⟩
    have census : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers,
        n ∈ [2,3,8,9,10,11,12,16,33,34,117,119,158,218,302] ∨ n ∈ [0,1,19,20,231] ∨ n = 59 := by
      decide
    rcases census _ (mi.childCalls.pending_number child call) with ordinaryCall | rest | exec
    · exact Sub.KfFields.ParentRaw.ordinary mi call child ordinaryCall ran
    · exact ioExit inv mi child rest ran
    · exact Sub.KfFields.ParentRaw.execve mi call child (BitVec.eq_of_toNat_eq exec) ran
  exit := fun inv mi child current found phase ran => exit_row mi (initEmpty inv) child current found phase ran
  retry := fun inv mi child step => retry inv mi child step

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
