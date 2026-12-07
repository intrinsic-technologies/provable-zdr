import LinuxUser.Machine.Profile
import ProvableZdr.Ladder.Observable

/-!
# Runs of a process

The environment drives a `LinuxUser` process with **decisions**: schedule a task, run one
instruction, reply to a pending syscall, or resume a blocked wait. A statement about every
sequence of decisions covers every schedule and every syscall result the model allows.

* `trace`, `syscalls`: what following decisions observes, and the syscalls it completes.
* `run`, `syscallsAfter`: the same after the first `n` of an infinite sequence of decisions.
* `Fair`, `NeverRejected`: the runs a statement covers. `CanAdvance`: such runs exist.
* `ExpectedSyscall`, `SyscallsAre`: the completed syscalls are the expected ones.
* `ProcessEndedWith`: the task is gone and any retained process has the reported exit status.
-/

namespace ProvableZdr.Ladder

open LinuxUser

/-- Why a trace stopped. -/
inductive TraceEnd where
  /-- The decisions ran out. -/
  | exhausted
  /-- The model rejected a decision. -/
  | rejected
  /-- The model reached a gap: a limit of the model, not a Linux outcome. -/
  | gap (reason : Gap)
  /-- The model found its own invariant broken (`Step.Result.brokenInvariant`): the model is
  wrong, not a Linux outcome. -/
  | brokenInvariant (what : String)
  /-- The process exited. -/
  | exited
  deriving DecidableEq

/-- The state where a trace stopped, the events along it, and why it stopped. -/
structure Trace where
  state : KernelState
  events : List Event
  ending : TraceEnd

/-- Follow `decisions` from `state` with the unmodified `LinuxUser.Engine.step`, until they run
out, or the first rejection, gap or exit. At a rejection or gap the state is the one before that
decision. -/
def trace (platform : Machine.Platform) (state : KernelState) : List Decision → Trace
  | [] => ⟨state, [], .exhausted⟩
  | decision :: rest =>
    match Engine.step platform state decision with
    | .reject => ⟨state, [], .rejected⟩
    | .gap reason => ⟨state, [], .gap reason⟩
    | .brokenInvariant what => ⟨state, [], .brokenInvariant what⟩
    | .next next events =>
      if (exitStatus? events).isSome then ⟨next, events, .exited⟩
      else
        let later := trace platform next rest
        { later with events := events ++ later.events }

/-- Count instruction, reply, resume, trigger, network, outside-pipe and external-reaping decisions. -/
def productive (decisions : List Decision) : Nat :=
  (decisions.filter fun
    | .schedule _ => false
    | .run _ | .reply _ | .resume _ _ | .trigger _ _ | .network _ _
    | .externalPipeEnd _ | .reapExternal _ => true).length

/-- A completed syscall.

* `tid`, `number`, `arguments`: the calling task, the syscall number and the argument registers.
* `passedBytes`: the bytes of its `write` buffer or `poll` array, read before it ran; empty for
  other syscalls.
* `result`: the returned value (for `rt_sigreturn`, the restored `RAX`); `none` for a syscall
  that does not return, such as `exit_group`. -/
structure Syscall where
  tid : Tid
  number : Nat
  arguments : Syscalls.RawArguments
  passedBytes : List UInt8
  result : Option Int

/-- The syscall that replying with `answers` in state `before` completes, if the model accepts
the reply. It runs the same handler, on the same request and answers, as `Engine.replySyscall`.
None is recorded for a task under a seccomp filter, or for a syscall that blocks: the model
completes that at a later `resume`, which `syscalls` does not follow. -/
def completedSyscall (platform : Machine.Platform) (before : KernelState)
    (answers : List Syscalls.Answer) : Option Syscall := do
  let tid ← before.external.current
  let task ← before.external.task? tid
  let .syscall entry := task.phase | none
  if !task.seccompFilters.isEmpty then none
  let arguments := Engine.syscallArguments entry.context
  let number := (entry.context.get .rax &&& 0xffffffff).toNat
  let .ok effect := Syscalls.execute before.external (BitVec.ofNat 64 number) arguments answers
    | none
  let .next _ _ := Engine.completeSyscall platform before tid effect | none
  let poll := number = Syscalls.Files.Poll.number.toNat
  let write := number = Syscalls.Files.Write.number.toNat
  let byteCount := if poll then 8 * arguments.arg2.toNat else arguments.arg3.toNat
  let address := if poll then arguments.arg1.toNat else arguments.arg2.toNat
  let passedBytes := if write ∨ poll then
      ((before.external.space? task.space).map fun space =>
        (space.readPrefix before.external.backing .read address byteCount).bytes)
        |>.getD []
    else []
  let result ← match effect.outcome with
    | .returns value => some (some value.toInt)
    | .restores context _ => some (some (context.get .rax).toInt)
    | .exits | .executes .. => some none
    | .blocked => none
  return { tid, number, arguments, passedBytes, result }

/-- The syscalls completed along the decisions `trace` follows. A rejected reply or a gap
completes none; an accepted `exit_group` reply completes one. -/
def syscalls (platform : Machine.Platform) (state : KernelState) :
    List Decision → List Syscall
  | [] => []
  | decision :: rest =>
    match Engine.step platform state decision with
    | .reject | .gap _ | .brokenInvariant _ => []
    | .next next events =>
      let calls := match decision with
        | .reply answers => (completedSyscall platform state answers).toList
        | _ => []
      if (exitStatus? events).isSome then calls
      else calls ++ syscalls platform next rest

/-- The first `count` of `decisions`. -/
def decisionsBefore (decisions : Nat → Decision) (count : Nat) : List Decision :=
  (List.range count).map decisions

/-- `decisions` never only schedule from some point on: they keep supplying `productive` decisions.
How long they delay, and which replies they give, is unconstrained. -/
def Fair (decisions : Nat → Decision) : Prop :=
  ∀ work, ∃ count, work ≤ productive (decisionsBefore decisions count)

/-! ## Expected syscalls -/

/-- A syscall as a program makes it.

* `number`: the syscall number.
* `arguments`: the leading argument registers the program sets; later ones are unconstrained.
* `passedBytes`: the bytes it passes (a `write` buffer or a `poll` array).
* `result`: the returned value; `none` if it does not return. -/
structure ExpectedSyscall where
  number : BitVec 64
  arguments : List (BitVec 64)
  passedBytes : List UInt8 := []
  result : Option Int

/-- The completed syscall `call` is `expected`, made by task `tid`. -/
structure SyscallIs (tid : Tid) (expected : ExpectedSyscall) (call : Syscall) : Prop where
  task : call.tid = tid
  number : call.number = expected.number.toNat
  arguments : expected.arguments <+:
    [call.arguments.arg1, call.arguments.arg2, call.arguments.arg3, call.arguments.arg4,
      call.arguments.arg5, call.arguments.arg6]
  passedBytes : call.passedBytes = expected.passedBytes
  result : call.result = expected.result

/-- The completed syscalls `calls` are `expected`, one for one and in order. -/
inductive SyscallsAre (tid : Tid) : List ExpectedSyscall → List Syscall → Prop
  | nil : SyscallsAre tid [] []
  | cons {expected : ExpectedSyscall} {call : Syscall} {rest : List ExpectedSyscall}
      {calls : List Syscall} :
      SyscallIs tid expected call → SyscallsAre tid rest calls →
        SyscallsAre tid (expected :: rest) (call :: calls)

/-! ## Runs

All runs use `Machine.Profile.platform`, the platform every program runs on. -/

/-- The trace after the first `n` of `decisions`, from `initial`. -/
def run (initial : KernelState) (decisions : Nat → Decision) (n : Nat) : Trace :=
  trace Machine.Profile.platform initial (decisionsBefore decisions n)

/-- The syscalls completed in `run initial decisions n`. -/
def syscallsAfter (initial : KernelState) (decisions : Nat → Decision) (n : Nat) :
    List Syscall :=
  syscalls Machine.Profile.platform initial (decisionsBefore decisions n)

/-- The model accepts every one of `decisions`: no prefix of them ends in a rejection. -/
def NeverRejected (initial : KernelState) (decisions : Nat → Decision) : Prop :=
  ∀ n, (run initial decisions n).ending ≠ .rejected

/-- An exhausted run has a finite accepted continuation that reaches an exit or makes productive
progress. Scheduling a task before it can run or receive a reply may take several decisions. -/
def CanAdvance (initial : KernelState) : Prop :=
  ∀ decisions n, (run initial decisions n).ending = .exhausted →
    ∃ continuation : List Decision,
      let later := trace Machine.Profile.platform (run initial decisions n).state continuation
      later.ending = .exited ∨ (later.ending = .exhausted ∧ 0 < productive continuation)

/-- Task `tid`'s process reported an exit satisfying `EventsAre`. The task is gone.
A process record retained for its parent carries the status reported for that PID. -/
structure ProcessEndedWith (initial : KernelState) (tid : Tid)
    (EventsAre : ProcessId → List Event → Prop) (final : Trace) : Prop where
  ended : ∃ task, initial.external.task? tid = some task ∧
    EventsAre task.process final.events ∧ final.state.external.task? tid = none ∧
    ∃ status, .exit task.process status ∈ final.events ∧
      ∀ process, final.state.external.process? task.process = some process →
        process.exitStatus = some status
  noCurrentTask : final.state.external.current = none

end ProvableZdr.Ladder
