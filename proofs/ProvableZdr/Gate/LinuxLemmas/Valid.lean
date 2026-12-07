import LinuxUser.KernelState

/-! # Per-subsystem predicates for `KernelData.valid` (lean-x86)

In lean-x86, `KernelData.valid` is a single conjunction. This module defines the named
per-subsystem conjunct groups used by the gate's process, task, and wait invariants
(`Procs.Facts`, `ProcessDomain`, retry/fork tables, `KernelStop`), in `LinuxUser.KernelData`:
- `tasksValid`: task-table well-formedness, checking `PendingExec.files` and blocked waits via
  `taskWaitValid`;
- `taskWaitValid`: `blockedWaitValid` excluding socket waits (checked by `socketWaitsValid`), so
  it depends only on `openFiles` (`blockedWait_congr`);
- `pidIdentitiesValid`: vacuous PID-identity uniqueness (`Process.pidIdentity = none`,
  `KernelData.nextPidIdentity = 0`, `pidIdentitiesValid_eq_true`), as lean-x86 models
  only AF_VSOCK sockets and allocates no PID identities;
- `processesValid`: process-table well-formedness;
- `spacesValid`: address-space well-formedness, grouping executable and interpreter file checks;
- `socketWaitsValid`: every held socket wait satisfies `socketWaitValid` (`SocketWait.valid`,
  `SocketTable.socketWaitValid_eq`), including waits still held by an exiting task.

`tasksValid_of_valid`, `processesValid_of_valid`, and `spacesValid_of_valid` project these parts
from `KernelData.valid`; `socketWaitsValid` is carried directly (`KernelStop.sockets`). -/

namespace LinuxUser.KernelData

open Std

/-- Wait well-formedness for a blocked call, matching `blockedWaitValid` on non-socket waits
(socket waits are checked by `socketWaitsValid`). -/
def taskWaitValid (s : KernelData) (wait : Wait) : Bool :=
  let hasPipe (file : OpenFileId) := (s.openFiles.openFiles.get? file).any fun opened =>
    opened.target.testPipe matches .is _
  match wait with
  | .eventfdRead file _ | .eventfdWrite file _ =>
    (s.openFiles.openFiles.get? file).any fun openFile => match openFile.target.testEventfd with
      | .is _ => true
      | .isNot | .unknown => false
  | .timerfdRead file _ =>
    (s.openFiles.openFiles.get? file).any fun openFile => match openFile.target.testTimerfd with
      | .is _ => true
      | .isNot | .unknown => false
  | .pipeRead file .. | .pipeWrite file .. => hasPipe file
  | .pipeReadv file buffers count | .pipeWritev file buffers count _ =>
    hasPipe file && count > 0 && count == (buffers.map (·.length)).sum &&
      buffers.all (fun b => AddressSpace.isUserRange b.address b.length)
  | .driver wait => wait.valid s.openFiles
  | .socket _ => true
  | .futex _ | .poll _ | .epoll _ | .pause | .child .. | .sleep _ | .mremap .. => true

/-- Task-table invariants: `current` resolves in `tasks` and is not blocked; every task finishing
an `execve` has a pending exec and is current only as its process's only thread; every pending
`execve` names existing files and a task in `.exec`; every task has a valid TID
(`0 < tid < pidMaxLimit`), belongs to a live process (`exitStatus.isNone`), while holding resources
resolves its address space, descriptor table, and filesystem context, and any blocked wait satisfies
`taskWaitValid`. -/
def tasksValid (s : KernelData) : Bool :=
  s.current.all (s.tasks.contains ·) &&
    s.currentTask?.all (fun task => !(task.phase matches .blocked _ _)) &&
    s.current.all (fun tid => (s.task? tid).all fun task =>
      task.phase != .exec || s.onlyThread tid task.process) &&
    s.pendingExecs.toList.all (fun (tid, work) => work.files.all s.fileSystem.metadata.contains &&
      (s.task? tid).any (fun t => t.phase == .exec)) &&
    s.tasks.toList.all (fun (tid, task) =>
      (0 < tid.val && tid.val < pidMaxLimit) &&
      (s.process? task.process).any (·.exitStatus.isNone) &&
      (!task.holdsResources || (s.spaces.contains task.space && s.fileTables.contains task.fileTable &&
        s.fsContexts.contains task.fsContext)) &&
      (task.phase != .exec || s.pendingExecs.contains tid) &&
      task.rseq.all RseqRegistration.valid &&
      (!task.rseqNotify || task.rseq.isSome) &&
      (match task.phase with
       | .blocked _ wait => s.taskWaitValid wait
       | _ => true))

end LinuxUser.KernelData

namespace LinuxUser

/-- Process PID identity (always `none` in lean-x86, which models no PID identities). -/
def Process.pidIdentity (_ : Process) : Option Nat := none

/-- PID-identity allocation counter (always `0` in lean-x86). -/
def KernelData.nextPidIdentity (_ : KernelData) : Nat := 0

/-- Held socket-wait well-formedness for AF_VSOCK waits (`SocketWait.valid`, `socketWaitValid_eq`,
lean-x86), written by case. The unused identity-counter parameter is ignored. -/
def SocketTable.socketWaitValid (table : SocketTable) (files : OpenFileTable) (_nextPidIdentity : Nat) :
    SocketWait → Bool
  | .vsock (.connect file) => (table.waitSocket? files file).any fun sock =>
    sock.vsockState?.any (· matches .connecting _ | .failed .. | .connected ..)
  | .vsock (.send transfer) | .vsock (.receive transfer) =>
    transfer.valid && transfer.remaining > 0 &&
      transfer.flags &&& Syscalls.Socket.Message.MSG_DONTWAIT == 0 &&
      (table.waitSocket? files transfer.file).any (·.vsockState?.any (· matches .connected ..))

end LinuxUser

namespace LinuxUser.KernelData

/-- Process PID identities are unique across thread groups and below the allocation counter. -/
def pidIdentitiesValid (s : KernelData) : Bool :=
  let identities := s.processes.toList.filterMap fun (_, proc) => proc.pidIdentity
  identities.all fun id => id < s.nextPidIdentity && identities.count id == 1

/-- Process-table invariants: namespace init names a live reaper task in `.namespaceInit` unless
in group exit; `notifyingChild` is set only when no task is current and names an exited process
with a parent thread and exited leader; every process has a valid PID (`0 < pid < pidMaxLimit`),
agrees with its leader task / `exitedLeader`, has an exit status or at least one task entry for the
process, including an exiting task, and its `parentThread`, when present, resolves to a task in
another process. -/
def processesValid (s : KernelData) : Bool :=
  s.pidIdentitiesValid &&
    (s.process? .namespaceInit).all (fun p => p.groupExit.isSome ||
      (s.task? s.namespaceReaper).any (·.process == .namespaceInit)) &&
    s.notifyingChild.all (fun pid => s.current.isNone && (s.process? pid).any
      (fun p => p.exitStatus.isSome && p.parentThread.isSome && p.exitedLeader.isSome)) &&
    s.processes.toList.all (fun (pid, process) =>
      (0 < pid.val && pid.val < pidMaxLimit) &&
      (match s.task? pid.leaderTid with
       | some leader => leader.process == pid && process.exitedLeader.isNone
       | none => process.exitedLeader.isSome) &&
      (process.exitStatus.isSome || s.tasks.toList.any fun (_, t) => t.process == pid) &&
      process.parentThread.all (fun owner => (s.task? owner).any (·.process != pid)))

/-- Every socket wait a task holds (`Task.heldWait`) satisfies `socketWaitValid`
(`SocketWait.valid`). -/
def socketWaitsValid (s : KernelData) : Bool :=
  s.tasks.toList.all fun (_, task) => match task.heldWait with
    | some (.socket wait) => s.sockets.socketWaitValid s.openFiles s.nextPidIdentity wait
    | _ => true

end LinuxUser.KernelData
