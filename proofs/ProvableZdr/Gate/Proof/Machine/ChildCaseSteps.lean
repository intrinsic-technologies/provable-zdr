import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Sub.KfFields.QuietSchedule
import ProvableZdr.Gate.Contracts.SyscallSites.Registers
import ProvableZdr.Gate.Proof.Machine.ChildReadWaits
import ProvableZdr.Gate.Proof.Machine.ChildPipeRetry
import ProvableZdr.Gate.Proof.Machine.ParentSocketRead
import ProvableZdr.Gate.Proof.Machine.ChildReadReply
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.Machine.ExtraDefs
import ProvableZdr.Gate.Proof.Machine.Extra.ChildIssueBytes
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenRetry
import ProvableZdr.Gate.Proof.Machine.EngineForkHistory
import ProvableZdr.Gate.Proof.Machine.ChildExecve
import ProvableZdr.Gate.Proof.Machine.RunTrap
import ProvableZdr.Gate.Proof.Machine.ScheduleRows
import ProvableZdr.Gate.Proof.MachineProcsRun
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame
import ProvableZdr.Gate.Proof.Sub.KfChild.QuietResume

/-! # The step cases of the two child fields

What `Fields/ChildCalls.lean` and `Fields/ChildFds.lean` cite: the gate half of `ChildCalls` and
`ChildFds` across each decision kind. The reply case splits by branch and, for a pending call, by
syscall number (`childReplyHandler`); external premises are passed explicitly as parameters.
This module does not import `SiteCase`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace ChildCases

/-- Wrappers reachable from the child arm of the measured fork, including its error paths. -/
def preExecSites : List SyscallSites.Site :=
  [.dup2, .setresgid, .setresuid, .prlimit64, .execve, .write, .pause, .exitGroup, .stopPause]

/-- Reply branch, the parent notification of an exited child: both fields on the kernel
`KernelData.notifyParent` returns (`ChildKept.notify`). -/
theorem childReplyNotify {h s w answers next es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (idle : s.external.current = none)
    (got : s.external.notifyParent answers = some (next, es)) :
    ChildGateCalls {s with external := next} ∧ ChildFdTables {s with external := next} ∧
      NoRseq {s with external := next} :=
  ⟨mi.childCalls.gate.of_frame (u := {s with external := next}) (ChildKept.notify got),
    mi.childFds.toChildFdTables.of_frame (u := {s with external := next}) (ChildKept.notify got),
    mi.childCalls.rseq.of_frame (u := {s with external := next}) (ChildKept.notify got)⟩

/-- REPLACES `childReplyOpenEngine`: the engine's `open` (2) with the source engine stdio
occupancy (`Extra.EngineStdio`, a component of `InvariantExtra`). The occupancy of 0, 1 and 2
makes the new descriptor at least 3; the frame is `Opens.effect_shape`, and the new description
is `/m` or `/t` (inodes 7 and 5) read-only, which `ChildEngineFile` allows. The old leaf's
statement implies this one (`Checks/invariant-extra.lean`). -/
theorem childReplyOpenEngine_of_stdio {h s w answers t r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (stdio : Extra.EngineStdio s) (call : KernelData.PendingSyscall s.external t)
    (child : t ≠ Spec.Gate.pid1) (number : Engine.syscallNumber call.entry.context = 2)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReplyEffect s r :=
  Extra.ChildTrack.engine_open_reply inv mi stdio call child number ran

private theorem slot_target {s : KernelState} {n : DescriptorNumber} {kind : OpenTarget → Prop}
    (slot : Pid1OptionalDescriptor s n kind) {file : OpenFile}
    (held : descriptorFile? s Spec.Gate.pid1 n = some file) : kind file.target :=
  KernelFrame.slot_target slot held

/-- Every descriptor of the task with a pending call names a regular file, a pipe end, a socket or
a driver file: PID 1's by `Pid1Fds`, a child's by `ChildFds`. -/
theorem callerTargets {s : KernelState} (mi : MachineInv s) {t : Tid}
    (call : KernelData.PendingSyscall s.external t) : Transfers.CallerTargets s.external :=
  KernelFrame.callerTargets mi call

/-- The descriptor an `ioctl` names: PID 1's is the NSM device (`Pid1NsmIoctl`) and the engine's
is its standard output, a pipe end; the forked gate copy issues no `ioctl`. -/
theorem ioctlSite {s : KernelState} (mi : MachineInv s) {t : Tid}
    (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 16) :
    Transfers.IoctlSite ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
      s.external :=
  KernelFrame.ioctlSite mi call number

/-- Reply leaf, `dup2` (33): only the forked gate copy issues it, and the descriptor it installs
is one of the three kept across `execve`. -/
theorem childReplyDup2 {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (source : Extra.ChildSource s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 33)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReplyEffect s r := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have init : t ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  have gate : childExecutable s t ≠ some 4 := by
    intro engine
    have listed := (mi.childCalls.engine.pending t init call engine).1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  rw [number] at ran
  obtain ⟨fields, kept⟩ := Handlers.dup2 mi.childCalls.gate mi.childFds.toChildFdTables mi.childCalls.rseq ready mi.sockets
    current
    init (fun file held => Extra.ChildDup2Progress.sources mi.childFds.gate source.dup2 t init call gate
      number file held) ran
  exact fields.reply kept

/-- Coverage premise of the `parent` conjunct (`Pid1OpenFlagsCloexec`): PID 1 passes `O_CLOEXEC`
to `open` and `pipe2`. Its owner is coverage (call-site registers). -/
theorem pid1OpenFlagsCloexec {h s w} (inv : Invariant installed h s w) (mi : MachineInv s) :
    Pid1OpenFlagsCloexec s := by
  intro call number
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨_, _, regs, _⟩ := mi.pid1Ctx.pending found phase
  have flagged : ((Engine.syscallArguments call.entry.context).arg2 &&& 0x80000 != 0) = true := by
    rcases number with h | h
    · exact regs.openFlags.1 (by rw [h]; rfl)
    · exact regs.openFlags.2.2 (by rw [h]; rfl)
  let flags := (Engine.syscallArguments call.entry.context).arg2
  change (flags &&& BitVec.twoPow 64 19 != 0) = true at flagged
  change flags.setWidth 32 &&& BitVec.twoPow 32 19 ≠ 0
  rw [BitVec.and_twoPow] at flagged ⊢
  rw [BitVec.getLsbD_setWidth]
  cases bit : flags.getLsbD 19
  · rw [bit] at flagged
    contradiction
  · decide

/-- Reply leaf, `pipe2` (293): only PID 1 issues it, and both ends are close-on-exec. -/
theorem childReplyPipe2 {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 293)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReplyEffect s r := by
  obtain ⟨current, _, _⟩ := pendingSyscall_lookup call
  have init : t = Spec.Gate.pid1 := by
    refine Classical.byContradiction (fun child => ?_)
    have listed := mi.childCalls.pending_number child call
    rw [number] at listed
    exact absurd listed (by decide)
  subst init
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have cloexec := pid1OpenFlagsCloexec inv mi call (.inr number)
  rw [number] at ran
  obtain ⟨fields, kept⟩ := Handlers.pipe2 mi.childCalls.gate mi.childFds.toChildFdTables mi.childCalls.rseq ready
    current cloexec ran
  exact fields.reply kept

/-- Reply leaf, `socket` (41): only PID 1 issues it, with `SOCK_CLOEXEC`
(`Coverage.Pid1CallRegisters.socket`). -/
theorem childReplySocket {s answers t r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 41)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReplyEffect s r := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have init : t = Spec.Gate.pid1 := by
    refine Classical.byContradiction (fun child => ?_)
    have listed := mi.childCalls.pending_number child call
    rw [number] at listed
    exact absurd listed (by decide)
  subst init
  obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
  have type := (registers.1.socket (by rw [number]; rfl)).2.1
  have cloexec : (Syscalls.Socket.Create.Arguments.decode
      (Engine.syscallArguments call.entry.context)).closeOnExec = true := by
    simp only [Syscalls.Socket.Create.Arguments.decode, Syscalls.Socket.Create.Arguments.closeOnExec,
      type]
    decide
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  rw [number] at ran
  obtain ⟨fields, kept⟩ := Handlers.socket mi.childCalls.gate mi.childFds.toChildFdTables mi.childCalls.rseq ready
    current cloexec ran
  exact fields.reply kept

/-- Reply leaf, `arch_prctl` (158): only the engine issues it, and the gate half of `ChildCalls`
reads no saved entry of the engine. -/
theorem childReplyArch {s answers t r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 158)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReplyEffect s r :=
  KernelFrame.childArchEffect mi call number ran

private theorem grow_socket (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (sid : SocketId) :
    (StackGrowth.grow k id start count permissions kind).socket? sid = k.socket? sid :=
  KernelFrame.grow_socket k id start count permissions kind sid

/-- One stage of an exit (`Syscalls.advanceExit`): cleanup, release or notify. The exiting task
is the one child (`procs`), so the stage is `Walk.advance_departs`. -/
theorem childExitDeparts {h s w answers t task work r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (current : s.external.current = some t)
    (found : s.external.task? t = some task) (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) =
      .ok r) : Departs s.external r.kernel ∧ Walk.NoRestore r.outcome :=
  KernelFrame.childExitDeparts mi current found phase ran

/-- A task that holds its resources has them: its group, address space, descriptor table and
filesystem context (`KernelData.tasksValid`). -/
private theorem task_resources {k : KernelData} (valid : k.tasksValid = true) {tid : Tid}
    {task : Task} (found : k.task? tid = some task) (holds : task.holdsResources = true) :
    (∃ p, k.process? task.process = some p) ∧ (∃ sp, k.space? task.space = some sp) ∧
    (∃ ft, k.fileTable? task.fileTable = some ft) ∧
    ∃ fc, k.fsContext? task.fsContext = some fc :=
  KernelFrame.task_resources valid found holds

/-- PID 1's descriptor table exists: the task tables are valid (`procs`) and PID 1 is alive. -/
theorem pid1Table {s} (mi : MachineInv s) (init : Task)
    (found : s.external.task? Spec.Gate.pid1 = some init) :
    (s.external.fileTable? init.fileTable).isSome = true := by
  obtain ⟨other, initFound, _, initAlive, _⟩ := mi.pid1.pid1Process.task
  obtain rfl : other = init := Option.some.inj (initFound.symm.trans found)
  obtain ⟨index, facts⟩ := mi.procs
  obtain ⟨_, _, ⟨files, tableOf⟩, _⟩ :=
    task_resources facts.tasks found (by simp [Task.holdsResources, initAlive])
  rw [tableOf]
  rfl

/-- No task is in `Task.Phase.exec`: such a task has a pending `execve` (`KernelData.tasksValid`,
which `procs` carries) and none is pending (`ChildGateCalls.noExec`). -/
theorem noExecPhase {s} (mi : MachineInv s) {t : Tid} {task : Task}
    (found : s.external.task? t = some task) : task.phase ≠ .exec :=
  KernelFrame.noExecPhase mi found

/-- Reply leaf, one stage of an exit. -/
theorem childReplyExit {h s w answers t task work r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (current : s.external.current = some t)
    (found : s.external.task? t = some task) (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) =
      .ok r) : ReplyEffect s r := by
  obtain ⟨departs, quiet⟩ := childExitDeparts inv mi current found phase ran
  exact .of_departs mi.childCalls.gate mi.childFds.toChildFdTables mi.childCalls.rseq
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) (pid1Table mi)
    departs quiet.1

/-- Coverage's `Pid1Phase.exit_kept`, in full: one exit stage keeps PID 1's saved context, leaves
default dispositions and a live init, restores no signal frame and does not end in `execve`'s
outcome. The first conjunct is `Coverage.Handled s r` unfolded. -/
theorem exitKept {h s w answers t task work r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (current : s.external.current = some t)
    (found : s.external.task? t = some task) (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) =
      .ok r) :
    (Coverage.Kept s.external r.kernel ∧ Files.DeliveryReady r.kernel ∧
        ∀ context fp, r.outcome ≠ .restores context fp) ∧
      (t = Spec.Gate.pid1 → ∀ entry stack, r.outcome ≠ .executes entry stack) := by
  obtain ⟨departs, quiet⟩ := childExitDeparts inv mi current found phase ran
  exact ⟨⟨departs.kept, departs.ready
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions), quiet.1⟩,
    fun _ => quiet.2⟩

/-- Coverage's `Pid1Phase.start_kept`, in full: the first return of a cloned thread keeps PID 1's
saved context and leaves the kernel ready for default delivery. -/
theorem startKept {h s w answers t task context address result}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (phase : task.phase = .starting context address)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start address) (Engine.cpuInfo P) =
      .ok result) :
    Coverage.Kept s.external result.kernel ∧ Files.DeliveryReady result.kernel := by
  have handled := Walk.run_action (Walk.cloneStart address) ran
  refine ⟨handled.kept ?_, handled.ready
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)⟩
  intro other entry selected got pending
  obtain rfl : t = Spec.Gate.pid1 := Option.some.inj (current.symm.trans selected)
  obtain rfl : task = other := Option.some.inj (found.symm.trans got)
  rw [phase] at pending
  cases pending

/-- A child task is the only task besides PID 1 (`procs`), in a group and with a descriptor
table that are not PID 1's. -/
theorem childApart {s t task} (mi : MachineInv s)
    (found : s.external.task? t = some task) (child : t ≠ Spec.Gate.pid1) :
    task.process ≠ .namespaceInit ∧
    (∀ other t', s.external.task? other = some t' → other = t ∨ other = Spec.Gate.pid1) ∧
    ∃ init, s.external.task? Spec.Gate.pid1 = some init ∧ init.holdsResources = true ∧
      init.fileTable ≠ task.fileTable ∧ init.process ≠ task.process :=
  KernelFrame.childApart mi found child

/-- The caller of a child call is the lone child of `Walk.Lone`: the `procs` field has at most
one task besides PID 1, in a group of its own whose parent is PID 1. -/
theorem loneChild {h s w t task} (inv : Invariant installed h s w) (mi : MachineInv s)
    (found : s.external.task? t = some task) (child : t ≠ Spec.Gate.pid1) :
    Walk.Lone s.external t task :=
  KernelFrame.loneChild mi found child

/-- `exit_group` (231). PID 1 does not issue it, so the caller is the lone child: its group's
exit is committed and its stages run, in place or one reply at a time. -/
theorem childExitGroupDeparts {h s w answers t r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Departs s.external r.kernel ∧ Walk.NoRestore r.outcome :=
  KernelFrame.childExitGroupDeparts mi call number ran

/-- Reply leaf, `exit_group` (231). -/
theorem childReplyExitGroup {h s w answers t r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReplyEffect s r := by
  obtain ⟨departs, quiet⟩ := childExitGroupDeparts inv mi call number ran
  exact .of_departs mi.childCalls.gate mi.childFds.toChildFdTables mi.childCalls.rseq
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) (pid1Table mi)
    departs quiet.1

/-- `forkCopies` with the pending-fork descriptors from the source facts (`ChildSource`),
instead of `forkPendingStatuses`. -/
theorem forkCopies_of_source {s} (mi : MachineInv s) (source : Extra.ChildSource s)
    (call : KernelData.PendingSyscall s.external Spec.Gate.pid1)
    (number : Engine.syscallNumber call.entry.context = 57) :
    ∀ fd file, descriptorFile? s Spec.Gate.pid1 fd = some file → ChildCopyTarget fd file := by
  obtain ⟨nsm, sock, model, p3, p4, p5, p6, p7, high⟩ := mi.fds.1
  obtain ⟨input, output, inputPipe, outputPipe, at2, at5, inTarget, inStatus, outTarget,
    outStatus⟩ := source.forkStatuses call number
  intro fd file held
  have split : ∀ m : Nat,
      m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ 8 ≤ m := by
    intro m
    omega
  rcases split fd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | big
  · rcases slot_target nsm held with marker | driver
    · exact .inl ⟨rfl, .inl marker⟩
    · exact .inl ⟨rfl, .inr ⟨2, driver⟩⟩
  · exact .inr (.inl ⟨rfl, slot_target sock held⟩)
  · obtain rfl : input = file := Option.some.inj (at2.symm.trans held)
    exact .inr (.inr (.inl ⟨rfl, inStatus, inputPipe, inTarget⟩))
  · exact .inr (.inr (.inr ⟨by decide, by decide, slot_target p3 held, fun h => absurd h (by decide)⟩))
  · exact .inr (.inr (.inr ⟨by decide, by decide, slot_target p4 held, fun h => absurd h (by decide)⟩))
  · obtain rfl : output = file := Option.some.inj (at5.symm.trans held)
    exact .inr (.inr (.inr ⟨by decide, by decide, ⟨outputPipe, outTarget⟩, fun _ => outStatus⟩))
  · exact .inr (.inr (.inr ⟨by decide, by decide, slot_target p6 held, fun h => absurd h (by decide)⟩))
  · exact .inr (.inr (.inr ⟨by decide, by decide, slot_target p7 held, fun h => absurd h (by decide)⟩))
  · rw [high fd big] at held
    cases held

/-- `childReplyFork` with the pending-fork descriptors from `ChildSource`. Reply leaf, `fork` (57). Only PID 1 issues it, with no child (`procs`): the new task is a
copy of PID 1 with no saved entry and close-on-exec copies of PID 1's descriptors. -/
theorem childReplyFork_of_source {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (source : Extra.ChildSource s)
    (call : KernelData.PendingSyscall s.external t)
    (pending : s.external.pendingSyscall? t = some call)
    (number : Engine.syscallNumber call.entry.context = 57)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReplyEffect s r := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have isInit : t = Spec.Gate.pid1 := by
    refine Classical.byContradiction (fun child => ?_)
    have listed := mi.childCalls.pending_number child call
    rw [number] at listed
    exact absurd listed (by decide)
  subst isInit
  obtain ⟨index, facts⟩ := mi.procs
  have solo := facts.fork call pending number
  have only : ∀ tid t', s.external.task? tid = some t' → tid = Spec.Gate.pid1 := by
    intro tid t' got
    rcases solo.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some got)) with eq | bad
    · exact eq
    · cases bad
  obtain ⟨init, initFound, _, initAlive, _⟩ := mi.pid1.pid1Process.task
  obtain rfl : init = call.task := Option.some.inj (initFound.symm.trans found)
  obtain ⟨⟨proc, procOf⟩, ⟨parent, spaceOf⟩, ⟨files, tableOf⟩, ⟨fs, fsOf⟩⟩ :=
    task_resources facts.tasks found (by simp [Task.holdsResources, initAlive])
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have start : Fields s s.external :=
    ⟨mi.childCalls.gate, mi.childFds.toChildFdTables, mi.childCalls.rseq, ready⟩
  rw [number] at ran
  have currentTask : s.external.currentTask? = some call.task := by
    simp [KernelData.currentTask?, current, found]
  obtain ⟨fields, kept⟩ := Walk.dispatch_fields (s := s) (post := Walk.NoRestore)
    (handler := LinuxUser.Syscalls.Handler.returning fun _ => LinuxUser.Syscalls.Fork.execute) rfl
    (fun body => by
      obtain ⟨v, inner, good⟩ := Walk.returning_run body
      refine ⟨?_, good⟩
      rcases Forks.fork_run
          (c := { kernel := s.external, answers := answers, cpu := Engine.cpuInfo P })
          current currentTask phase
          (by unfold KernelData.currentProcess?; rw [currentTask]; exact procOf)
          (by unfold KernelData.currentSpace?; rw [currentTask]; exact spaceOf)
          (by unfold KernelData.currentFileTable?; rw [currentTask]; exact tableOf)
          (fs := fs) (by unfold KernelData.currentFsContext?; rw [currentTask]; exact fsOf)
          inner with
        same | ⟨n, child, group, made⟩
      · rw [same]
        exact start
      · exact Forks.fields made current mi.childCalls.gate mi.childFds.toChildFdTables mi.childCalls.rseq ready only found
          procOf spaceOf tableOf (forkCopies_of_source mi source call number))
    ran
  exact fields.reply kept

/-- Reply leaf, `open` (2) by PID 1: it passes `O_CLOEXEC`, so the new descriptor is one its
forked copies drop at `execve`. -/
theorem childReplyOpenInit {h s w answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external Spec.Gate.pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReplyEffect s r := by
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have cloexec := pid1OpenFlagsCloexec inv mi call (.inl number)
  rw [number] at ran
  obtain ⟨fields, kept⟩ := Opens.init_fields
    ⟨mi.childCalls.gate, mi.childFds.toChildFdTables, mi.childCalls.rseq, ready⟩ current found cloexec ran
  exact fields.reply kept

/-- `execve` (59). Neither PID 1 nor the engine issues it, so the caller is the lone forked gate
copy, the only thread of its group: the call fails in place, ends the task, or installs the new
image, and no outcome restores a saved context. -/
theorem childExecveFilesFilters {h s w answers t r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    (Fields s r.kernel ∧ Coverage.Kept s.external r.kernel ∧ FilesKept s.external r.kernel ∧ Execs.EmptyFilters r.kernel) ∧
      ∀ context fp, r.outcome ≠ .restores context fp :=
  KernelFrame.childExecveFilesFilters mi call number ran

theorem childExecveFiles {h s w answers t r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    (Fields s r.kernel ∧ Coverage.Kept s.external r.kernel ∧ FilesKept s.external r.kernel) ∧
      ∀ context fp, r.outcome ≠ .restores context fp :=
  KernelFrame.childExecveFiles mi call number ran

theorem childExecveRun {h s w answers t r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    (Fields s r.kernel ∧ Coverage.Kept s.external r.kernel) ∧
      ∀ context fp, r.outcome ≠ .restores context fp :=
  KernelFrame.childExecveRun mi call number ran

/-- Reply leaf, `execve` (59). -/
theorem childReplyExecve {h s w answers t r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReplyEffect s r := by
  obtain ⟨⟨fields, _⟩, kept⟩ := childExecveRun inv mi call number ran
  exact ⟨fields.gate, fields.fds, fields.rseq, fields.ready, kept⟩

/-- Reply branch, a pending syscall: its number is on the census (`pid1Ctx` for PID 1,
`childCalls` for a child); the proved handler leaves give `Handled`, the rest is
`childReplyOpen`. -/
theorem childReplyHandler {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (source : Extra.ChildSource s) (call : KernelData.PendingSyscall s.external t)
    (pending : s.external.pendingSyscall? t = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReplyEffect s r := by
  have census : (Engine.syscallNumber call.entry.context).toNat ∈ childReplyNumbers := by
    by_cases init : t = Spec.Gate.pid1
    · subst init
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
      exact pid1_reply_census _ registers.1.allowed
    · exact child_reply_census _ (mi.childCalls.pending_number init call)
  rcases child_reply_census_split _ census with closed | fields | remaining
  · have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    obtain ⟨handled, kept⟩ := Handlers.closed ready mi.sockets (callerTargets mi call)
      (ioctlSite mi call) closed ran
    exact .of_replied mi.childCalls.gate mi.childFds.toChildFdTables mi.childCalls.rseq handled.replied
      (handled.ready ready) kept.1
  · rcases List.mem_cons.mp fields with dup | fields
    · exact childReplyDup2 inv mi source call (BitVec.eq_of_toNat_eq dup) ran
    rcases List.mem_cons.mp fields with sock | fields
    · exact childReplySocket mi call (BitVec.eq_of_toNat_eq sock) ran
    rcases List.mem_cons.mp fields with arch | fields
    · exact childReplyArch mi call (BitVec.eq_of_toNat_eq arch) ran
    · have number : Engine.syscallNumber call.entry.context = 293 :=
        BitVec.eq_of_toNat_eq (by simpa using fields)
      exact childReplyPipe2 inv mi call number ran
  · have split : (Engine.syscallNumber call.entry.context).toNat = 2 ∨
        (Engine.syscallNumber call.entry.context).toNat = 59 ∨
        (Engine.syscallNumber call.entry.context).toNat = 57 ∨
        (Engine.syscallNumber call.entry.context).toNat = 231 := by
      simp only [openReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at remaining ⊢
      omega
    rcases split with opens | exec | fork | group
    · by_cases init : t = Spec.Gate.pid1
      · subst init
        exact childReplyOpenInit inv mi call (BitVec.eq_of_toNat_eq opens) ran
      · exact childReplyOpenEngine_of_stdio inv mi source.stdio call init (BitVec.eq_of_toNat_eq opens) ran
    · exact childReplyExecve inv mi call (BitVec.eq_of_toNat_eq exec) ran
    · exact childReplyFork_of_source inv mi source call pending (BitVec.eq_of_toNat_eq fork) ran
    · exact childReplyExitGroup inv mi call (BitVec.eq_of_toNat_eq group) ran

/-- Coverage's `Pid1Phase.handler_kept` for the 26 proved numbers (`closedReplyNumbers` and
`fieldReplyNumbers`): the handler keeps `Coverage.Kept`, leaves the kernel ready for default
delivery, restores no signal frame and does not end in `execve`'s outcome. `Handled.kept`'s
`NotFork` premise holds because 57 is not among these numbers. -/
theorem childHandlerKept {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t)
    (proved : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers ∨
      (Engine.syscallNumber call.entry.context).toNat ∈ fieldReplyNumbers)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Coverage.Kept s.external r.kernel ∧ Files.DeliveryReady r.kernel ∧
      Walk.NoRestore r.outcome :=
  KernelFrame.childHandlerKept mi call proved ran

/-- Coverage's `Pid1Phase.handler_kept`, for every pending call: all thirty reply numbers. The
outcome of `execve` (59) is `.executes`, and PID 1 does not issue it. -/
theorem handlerKept {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    {call : KernelData.PendingSyscall s.external t}
    (pending : s.external.pendingSyscall? t = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    (Coverage.Kept s.external r.kernel ∧ Files.DeliveryReady r.kernel ∧
        ∀ context fp, r.outcome ≠ .restores context fp) ∧
      (t = Spec.Gate.pid1 → ∀ entry stack, r.outcome ≠ .executes entry stack) :=
  KernelFrame.handlerKept mi pending ran

/-- Reply leaf, the completion of an `execve` whose peers have gone (`Syscalls.finishExec`): no
task is in the `.exec` phase (`noExecPhase`), so the branch does not occur. -/
theorem childReplyExec {h s w answers t task r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (current : s.external.current = some t)
    (found : s.external.task? t = some task) (phase : task.phase = .exec)
    (ran : Syscalls.runOutcome s.external answers Syscalls.finishExec (Engine.cpuInfo P) = .ok r) :
    ReplyEffect s r :=
  (noExecPhase mi found phase).elim

/-- Reply branch, the first return of a cloned thread (`Syscalls.Clone.start`): the TID store,
then the thread enters user mode. -/
theorem childReplyStart {h s w answers t task context address result}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (phase : task.phase = .starting context address)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start address) (Engine.cpuInfo P) =
      .ok result) :
    ReplyEffect s ⟨.returns 0,
      result.kernel.modifyTask t fun task => {task with phase := .user}, result.events⟩ := by
  obtain ⟨rows, live⟩ := (Walk.run_action (Walk.cloneStart address) ran).started t
  exact .of_replied mi.childCalls.gate mi.childFds.toChildFdTables mi.childCalls.rseq rows
    (live (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions))
    (fun _ _ => nofun)

/-- Both child fields across a reply: the branch split and the completion frame are
`reply_fields`; the five leaves above are the handlers' own effects. -/
theorem childFields_step_reply {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (source : Extra.ChildSource s) (step : Engine.step P s (.reply answers) = .next u es) :
    ChildGateCalls u ∧ ChildFdTables u ∧ NoRseq u :=
  reply_fields (fun tid task found => mi.seccomp tid task found) step
    (fun _ idle got => childReplyNotify inv mi idle got)
    (fun _ call _ pending ran => childReplyHandler inv mi source call pending ran)
    (fun _ _ _ _ current found phase ran => childReplyExit inv mi current found phase ran)
    (fun _ _ _ current found phase ran => childReplyExec inv mi current found phase ran)
    (fun _ _ _ _ _ current found phase ran => childReplyStart inv mi current found phase ran)

theorem childGateCalls_step_reply {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (source : Extra.ChildSource s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ChildGateCalls u :=
  (childFields_step_reply inv mi source step).1

/-- Valid process rows retain the wait kind installed by the measured handlers. -/
theorem reachedWaits {h s w} (inv : Invariant installed h s w) (mi : MachineInv s) :
    ∀ tid task entry wait, s.external.task? tid = some task →
      task.phase = .blocked entry wait → GateWait wait := by
  obtain ⟨_, facts⟩ := mi.procs
  exact facts.waits

/-- The resumed task, retries and release sweep preserve the child fields and open descriptions. -/
theorem resumedFieldsFiles {h s w u es tid answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es) :
    Fields s u.external ∧ FilesKept s.external u.external := by
  obtain ⟨result, ran, rfl⟩ := Resume.resume_cases step
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  exact Resume.Fields.resume_files_ready (s := s)
    ⟨mi.childCalls.gate, mi.childFds.toChildFdTables, mi.childCalls.rseq, ready⟩ mi.sockets
    (fun task entry wait => reachedWaits inv mi tid task entry wait) ran

/-- The gate half of `ChildCalls`, `ChildFds` and `NoRseq` across a resume decision. -/
theorem childFields_step_resume {h s w u es tid answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es) :
    ChildGateCalls u ∧ ChildFdTables u ∧ NoRseq u := by
  obtain ⟨result, ran, rfl⟩ := Resume.resume_cases step
  have fields := (resumedFieldsFiles inv mi step).1
  exact ⟨fields.gate, fields.fds, fields.rseq⟩

theorem childGateCalls_step_resume {h s w u es tid answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es) :
    ChildGateCalls u :=
  (childFields_step_resume inv mi step).1

theorem childGateCalls_step_schedule {h s w u es tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.schedule tid) = .next u es) :
    ChildGateCalls u :=
  mi.childCalls.gate.of_frame
    (ChildKept.schedule (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step)

theorem childFds_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    ChildFds u :=
  ⟨mi.childFds.toChildFdTables.of_run ProvableZdr.Gate.FrameProofs.generatedPlatformFrame mi.pid1.pid1Process
    mi.defaultActions step, ChildFds.readWaits_run inv mi step⟩

/-- An ordinary child reply preserves all blocked engine reads, including read/readv
returning an errno or newly parking on a pipe. -/
theorem childReadWaits_closed {s u : KernelState} {answers es tid} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ Spec.Gate.pid1)
    (lookup : s.external.pendingSyscall? tid = some call)
    (closed : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers)
    (step : Engine.step P s (.reply answers) = .next u es) : ChildFds.BlockedReadPipe u := by
  obtain ⟨cur, found, _⟩ := pendingSyscall_lookup call
  simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
    lookup, Engine.replySyscall, Engine.seccompVerdict, mi.seccomp tid call.task found] at step
  cases ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
  | error stop => rw [ran] at step; cases stop <;> contradiction
  | ok r =>
    rw [ran] at step
    have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    obtain ⟨handled, normal⟩ := Handlers.closed ready mi.sockets (callerTargets mi call)
      (ioctlSite mi call) closed ran
    exact @ChildFds.readWaits_child_handler s u tid answers r es mi call child ran handled normal step

theorem childFds_step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ChildFds u := by
  refine ⟨(childFields_step_resume inv mi step).2.1, ?_⟩
  by_cases init : tid = Spec.Gate.pid1
  · subst tid
    by_cases receive : ∃ task entry it, s.external.task? Spec.Gate.pid1 = some task ∧
        task.phase = .blocked entry (.socket (.vsock (.receive it)))
    · obtain ⟨task, entry, it, found, phase⟩ := receive
      exact (pid1_receive_resume mi found phase step).2
    · by_cases sleeping : ∃ task entry wait, s.external.task? Spec.Gate.pid1 = some task ∧
          task.phase = .blocked entry wait ∧ SleepOrPause wait
      · obtain ⟨task, entry, wait, found, phase, kind⟩ := sleeping
        exact (pid1_sleep_or_pause mi found phase kind step).2
      · exact ChildFds.readWaits_resume inv mi step
          (fun t e it row phase => receive ⟨t, e, it, row, phase⟩)
          (fun t e wait row phase kind => sleeping ⟨t, e, wait, row, phase, kind⟩)
  · exact ChildFds.readWaits_child_resume mi init step

theorem childFds_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    ChildFds u :=
  ⟨mi.childFds.toChildFdTables.of_frame
    (ChildKept.schedule (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step), ChildFds.readWaits_schedule inv mi step⟩

/-! ## No rseq registration (`ChildCalls.rseq`) -/

theorem childRseq_step_run {h s w u es inputs} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.run inputs) = .next u es) : NoRseq u :=
  mi.childCalls.rseq.of_run ProvableZdr.Gate.FrameProofs.generatedPlatformFrame mi.pid1.pid1Process
    mi.defaultActions step

theorem childRseq_step_reply {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (source : Extra.ChildSource s)
    (step : Engine.step P s (.reply answers) = .next u es) : NoRseq u :=
  (childFields_step_reply inv mi source step).2.2

theorem childRseq_step_resume {h s w u es tid answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es) :
    NoRseq u :=
  (childFields_step_resume inv mi step).2.2

theorem childRseq_step_schedule {h s w u es tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.schedule tid) = .next u es) : NoRseq u :=
  mi.childCalls.rseq.of_frame
    (ChildKept.schedule (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step)

/-! ## The engine has no pending signal but a queued `SIGKILL` (`ChildCalls.quiet`)

Open: the four cases below. Each needs the frame to say that no task gains a pending signal
except by `kill` (which queues the signal it wakes for) and by the caller's own `SIGPIPE` or
`SIGXFSZ` (which the engine's descriptors rule out or which is fatal at once). -/

/-- A task whose signal row and executable survive an instruction can use
the pre-instruction quietness proof. -/
private theorem quiet_of_signal_rows {s u : KernelState} (old : EngineQuiet s)
    (frame : SetterFrame s.external u.external)
    (image : ∀ id t, u.external.task? id = some t → childExecutable u id = childExecutable s id) :
    EngineQuiet u := by
  intro id t p child row engine group active live clean
  have taskEq := frame.tasks id
  rw [row, Option.map_some] at taskEq
  obtain ⟨b, before, eq⟩ := Option.map_eq_some_iff.mp taskEq.symm
  obtain ⟨process, work, pending, wake, mask⟩ :
      b.process = t.process ∧ b.exitWork = t.exitWork ∧ b.pendingSignals = t.pendingSignals ∧
      b.sharedSignalWake = t.sharedSignalWake ∧ b.blockedSignals = t.blockedSignals := by
    simpa only [taskSignalView, Prod.mk.injEq] using eq
  have groupEq := frame.processes t.process
  rw [group, Option.map_some] at groupEq
  obtain ⟨g, prior, eq⟩ := Option.map_eq_some_iff.mp groupEq.symm
  obtain ⟨shared, exiting, _⟩ :
      g.sharedPending = p.sharedPending ∧ g.groupExit = p.groupExit ∧ _ := by
    simpa only [processSignalView, Prod.mk.injEq] using eq
  have calm := old id b g child before ((image id t row).symm.trans engine)
    (process ▸ prior) (work.trans active) (exiting.trans live)
    (by simpa only [pending, shared] using clean)
  simpa only [Task.signalPending, Task.unblockedSignals, wake, pending, mask] using calm

theorem childQuiet_step_run {h s w u es inputs} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.run inputs) = .next u es) : EngineQuiet u := by
  let platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  let Q (k : KernelData) := EngineQuiet {s with external := k}
  obtain normal | ⟨tid, owner, mid, trap, ref, _, _, ran, _, _, edge⟩ :=
    Files.run_relation_or_trapped (fun k v => Q k → Q v) (fun i owner ran old => by
      have kept := ChildKept.attempt platform i owner ran
      have groups := (Files.attempt_processes platform i owner ran).2.1
      apply quiet_of_signal_rows old
        ⟨fun q => (attempt_signalFrame platform.signalFrame q i owner ran).symm,
          fun q => by simp only [KernelData.process?, groups]⟩
      intro q t row
      obtain ⟨b, before, props⟩ := kept.tasks q t row
      exact childExecutable_of_task kept.exe row before props.1)
    (fun {k v tid} caller e prior old => by
      have found : v.task? tid = some caller.task := Option.get_mem caller.present
      apply quiet_of_signal_rows (prior old)
      · apply (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.set_task_from_source)
          (.refl v) found
        have ph : caller.task.phase = .user := Procs.user_of_isUser caller.user
        simp [taskSignalView, Task.exitWork, ph]
      · intro q t row
        simp only [childExecutable, task?_setTask]
        split
        · subst q
          rw [found]
          rfl
        · rfl) step
  · exact normal mi.childCalls.quiet
  · obtain ⟨proc, sig, present, other, rfl⟩ := accepted_trap_groupExit mi owner ran ref edge
    obtain ⟨_, facts⟩ := mi.procs
    have midFacts := (facts.attempt platform inputs owner (.inr (.inr ⟨trap, ran⟩))).1
    have lead := midFacts.leaders tid ref.task (Option.get_mem ref.present)
    have domain := Procs.domain_of_child_group midFacts (id := tid)
      (fun eq => other (lead.trans (congrArg Tid.toProcessId eq))) (lead ▸ present)
    let status := ExitStatus.killed sig true
    let members := mid.external.threadsInOrder ref.task.process
    have rows := ScheduleRows.group_exit mid.external ref.task.process proc status members
    intro q t p child row _ group _ live _
    have taskEq := rows.tasks q
    rw [row, Option.map_some] at taskEq
    obtain ⟨b, before, eq⟩ := Option.map_eq_some_iff.mp taskEq.symm
    have identity : t.process = q.toProcessId :=
      (congrArg Prod.fst eq).symm.trans (midFacts.leaders q b before)
    have same := (domain.task q
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some before))).resolve_left child
    cases Option.some.inj same
    have committed := startGroupExit_commits mid.external present status members
    rw [← lead] at identity
    let final := VM.startGroupExitMembers mid.external ref.task.process proc status members
    change final.process? t.process = some p at group
    change (final.process? ref.task.process).bind Process.groupExit = _ at committed
    have foundGroup : final.process? ref.task.process = some p := identity ▸ group
    rw [foundGroup, Option.bind_some, live] at committed
    contradiction

theorem childQuiet_step_resume {h s w u es tid answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es) :
    EngineQuiet u :=
  Sub.KfChild.engineQuiet_resume inv mi step

theorem childQuiet_step_schedule {h s w u es tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.schedule tid) = .next u es) :
    EngineQuiet u :=
  Sub.KfFields.engineQuiet_schedule mi step

end ChildCases

end ProvableZdr.Gate.Proof
