import ProvableZdr.Gate.Proof.ProcessDomain
import ProvableZdr.Gate.Contracts.Coverage.MachineFields
import LinuxUserProofs.Process.SocketProjection
import LinuxUserProofs.VM.Decisions
import ProvableZdr.Gate.Proof.Files.BootReferences
import ProvableZdr.Gate.LinuxLemmas.LoadInit

/-! # Child fields of the machine invariant

`ChildCalls` classifies the saved syscall entry of every task other than PID 1, and `ChildFds`
its descriptor table. A child is the gate's forked copy until `execve` installs `/engine`
(inode 4) as its address space's executable, and the engine afterwards; the split is the one
`permittedCall` makes (`Spec/Gate/Claim.lean:104-107`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The executable of task `tid`'s address space, spelled as `permittedCall` spells it. -/
def childExecutable (s : KernelState) (tid : Tid) : Option FileId :=
  ((s.external.task? tid).bind (fun t => s.external.space? t.space)).bind (·.executable)

/-- The phases that keep the entry of a call that has left the pending state: a blocked call
(whose entry `Edge.call` reads on `.resume`) and a call a signal interrupted. -/
def ChildWaiting (phase : Task.Phase) (entry : SyscallEntry) : Prop :=
  (∃ wait, phase = .blocked entry wait) ∨ ∃ code, phase = .interrupted entry code

/-- The numbers the forked gate copy issues before `execve` takes effect
(`gateway/crates/zdr-gate/src/engine.rs`, `child` and `Request::fork`): `write` of the status
byte, `dup2`, `pause`, `execve`, `setresuid`, `setresgid`, `exit_group`, `prlimit64`. -/
def childGateNumbers : List Nat := [1,33,34,59,117,119,231,302]

/-- A saved entry issued by one of the measured gate wrappers, with a child number. -/
structure ChildWrapperEntry (entry : SyscallEntry) : Prop where
  row : ∃ pc : BitVec 64, entry.returnPoint.rip = BitVec.add pc 2 ∧
    (pc.toNat, (Engine.syscallNumber entry.context).toNat) ∈ Coverage.syscallRows
  allowed : (Engine.syscallNumber entry.context).toNat ∈ childGateNumbers

/-- A saved entry of the exec'ed engine obeys the number and register rules. -/
structure ChildEngineEntry (entry : SyscallEntry) : Prop where
  allowed : (Engine.syscallNumber entry.context).toNat ∈ Llama2c.allowedNumbers
  args : Llama2c.argsOk (Engine.syscallNumber entry.context).toNat
    (Engine.syscallArguments entry.context) = true

/-- Before `execve`: every saved entry of a child is at a gate wrapper. -/
structure ChildGateCalls (s : KernelState) : Prop where
  pending : ∀ tid, tid ≠ pid1 → ∀ ref : KernelData.PendingSyscall s.external tid,
    childExecutable s tid ≠ some 4 → ChildWrapperEntry ref.entry
  waiting : ∀ tid task entry, tid ≠ pid1 → s.external.task? tid = some task →
    ChildWaiting task.phase entry → childExecutable s tid ≠ some 4 → ChildWrapperEntry entry
  /-- PID 1 runs the gate, `/init`, inode 3 of the boot root: it does not issue `execve`. -/
  init : ∀ task, s.external.task? pid1 = some task → childExecutable s pid1 = some 3
  /-- No `execve` is pending: only an `execve` with live peer threads leaves one, and the gate
  copy that issues `execve` is alone in its group. With `KernelData.tasksValid` no task is in
  `Task.Phase.exec`. -/
  noExec : s.external.pendingExecs.isEmpty = true

/-- PID 1's task descends from PID 1's task, with the same executable. -/
theorem ChildGateCalls.init_of_task {s u : KernelState} (old : ChildGateCalls s)
    (same : ∀ new, u.external.task? pid1 = some new →
      ∃ prev, s.external.task? pid1 = some prev ∧
        childExecutable u pid1 = childExecutable s pid1) :
    ∀ task, u.external.task? pid1 = some task → childExecutable u pid1 = some 3 := by
  intro task found
  obtain ⟨prev, was, eq⟩ := same task found
  rw [eq]
  exact old.init prev was

/-- PID 1 is never the engine. -/
theorem ChildGateCalls.notEngine {s : KernelState} (gate : ChildGateCalls s) :
    childExecutable s pid1 ≠ some 4 := by
  intro bad
  cases found : s.external.task? pid1 with
  | none => simp [childExecutable, found] at bad
  | some task =>
    rw [gate.init task found] at bad
    exact absurd bad (by decide)

/-- After `execve`: every saved entry of the engine obeys the rules, and a pending `open`
names `/m` or `/t` (`CallOk`'s third conjunct; the caller is the current task). Its preservation
is the engine projection's premise (`MachineInv.childEngineCalls`). -/
structure ChildEngineCalls (s : KernelState) : Prop where
  pending : ∀ tid, tid ≠ pid1 → ∀ ref : KernelData.PendingSyscall s.external tid,
    childExecutable s tid = some 4 → ChildEngineEntry ref.entry ∧
      ((Engine.syscallNumber ref.entry.context).toNat = Llama2c.SYS_open →
        Llama2c.OpenPathOk s (Engine.syscallArguments ref.entry.context).arg1)
  waiting : ∀ tid task entry, tid ≠ pid1 → s.external.task? tid = some task →
    ChildWaiting task.phase entry → childExecutable s tid = some 4 → ChildEngineEntry entry

/-- No task holds an rseq registration: no reached task issues `rseq` (334), `fork` copies the
parent's, and `execve` and exit clear it. With the task validity the procs field carries (a
refresh is pending only on a registered task), no task has `rseqNotify` set, which is lxp's
`SiteFrame.refresh` on the engine (`ChildCalls.refresh`). -/
def NoRseq (s : KernelState) : Prop :=
  ∀ tid task, s.external.task? tid = some task → task.rseq = none

/-- The only signal that makes a live engine pending is a queued `SIGKILL`: an engine task that
is not exiting, in a group that is not exiting, with no `SIGKILL` in its own queue or its group's,
has no pending signal. The guards are those of `MachineSignals.ActiveSigkillQueuedDying`. This is
lxp's `SiteFrame.quiet` before PID 1's `kill`; after it the engine's wake flag is set, so the
unconditional form is false. -/
def EngineQuiet (s : KernelState) : Prop :=
  ∀ tid task proc, tid ≠ pid1 → s.external.task? tid = some task →
    childExecutable s tid = some 4 → s.external.process? task.process = some proc →
    task.exitWork = none → proc.groupExit = none →
    (∀ info, info ∈ task.pendingSignals ∨ info ∈ proc.sharedPending →
      info.number ≠ Signal.SIGKILL) →
    task.signalPending = false

structure ChildCalls (s : KernelState) : Prop where
  gate : ChildGateCalls s
  engine : ChildEngineCalls s
  rseq : NoRseq s
  quiet : EngineQuiet s

/-- The three descriptors `child` installs with `dup2`: 0 is the read end of the input pipe,
1 and 2 the write end of the output pipe (`pipe2` gives the ends statuses 0 and 1). -/
def ChildStdio (fd : DescriptorNumber) (file : OpenFile) : Prop :=
  (fd = 0 ∧ file.status = 0 ∧ ∃ pipe, file.target = .pipe pipe) ∨
  ((fd = 1 ∨ fd = 2) ∧ file.status = 1 ∧ ∃ pipe, file.target = .pipe pipe)

/-- What a close-on-exec copy of PID 1's descriptor `fd` can be: the marker or NSM at 0, a socket
at 1, the read end of the input pipe at 2, a pipe end at 3 to 7 (at 5 the write end of the output
pipe), and nothing above. Slots 2 and 5 are the sources of the child's three `dup2` calls, so
their statuses are recorded (`ForkPipeStatuses` at PID 1's fork site). -/
def ChildCopyTarget (fd : DescriptorNumber) (file : OpenFile) : Prop :=
  (fd = 0 ∧ (file.target = .file 6 ∨ ∃ node, file.target = .driver (.nsm node))) ∨
  (fd = 1 ∧ ∃ socket, file.target = .socket socket) ∨
  (fd = 2 ∧ file.status = 0 ∧ ∃ pipe, file.target = .pipe pipe) ∨
  (3 ≤ fd ∧ fd ≤ 7 ∧ (∃ pipe, file.target = .pipe pipe) ∧ (fd = 5 → file.status = 1))

/-- What the engine can hold: its three inherited pipe ends, and read-only descriptions of the
model (inode 7) and the tokenizer (inode 5) from descriptor 3 up. -/
def ChildEngineFile (fd : DescriptorNumber) (file : OpenFile) : Prop :=
  ChildStdio fd file ∨
    (3 ≤ fd ∧ (file.target = .file 7 ∨ file.target = .file 5) ∧ file.status.toNat % 4 = 0)

/-- PID 1 opens every descriptor close-on-exec, so a forked copy starts with no descriptor that
survives `execve`. -/
def Pid1CloseOnExec (s : KernelState) : Prop :=
  ∀ task table fd entry, s.external.task? pid1 = some task →
    s.external.fileTable? task.fileTable = some table →
    table.descriptors.get? fd = some entry →
    (s.external.openFiles.openFiles.get? entry.openFileId).isSome = true →
    entry.closeOnExec = true

/-- Before `execve`: a descriptor kept across `execve` is one of the three `dup2` targets, and
every other one is a close-on-exec copy of a PID-1 descriptor. -/
def ChildGateFds (s : KernelState) : Prop :=
  ∀ tid task table fd entry file, tid ≠ pid1 → s.external.task? tid = some task →
    childExecutable s tid ≠ some 4 →
    s.external.fileTable? task.fileTable = some table →
    table.descriptors.get? fd = some entry →
    s.external.openFiles.openFiles.get? entry.openFileId = some file →
    (entry.closeOnExec = false → ChildStdio fd file) ∧
    (entry.closeOnExec = true → ChildCopyTarget fd file)

/-- After `execve`: only the three pipe ends and the two read-only files. -/
def ChildEngineFds (s : KernelState) : Prop :=
  ∀ tid fd file, tid ≠ pid1 → childExecutable s tid = some 4 →
    descriptorFile? s tid fd = some file → ChildEngineFile fd file

/-- No child shares PID 1's descriptor table: `fork` gives the child a copy under a new identity,
so what a child installs or closes is invisible to PID 1, and conversely. -/
def ChildOwnTable (s : KernelState) : Prop :=
  ∀ tid task init, tid ≠ pid1 → s.external.task? tid = some task →
    s.external.task? pid1 = some init → task.fileTable ≠ init.fileTable

/-- The table clauses also hold on intermediate handler kernels before syscall completion. -/
structure ChildFdTables (s : KernelState) : Prop where
  parent : Pid1CloseOnExec s
  gate : ChildGateFds s
  engine : ChildEngineFds s
  own : ChildOwnTable s

namespace ChildFds

/-- A scalar or vectored pipe read retains this open-file identity in its wait. -/
def PipeReadOf (w : Wait) (id : OpenFileId) : Prop :=
  (∃ addr count, w = .pipeRead id addr count) ∨
    ∃ buffers count, w = .pipeReadv id buffers count

/-- The retained pipe at a blocked engine read belongs to the descriptor in the saved
registers of that entry. Other calls and other waits place no demand on this predicate. -/
def BlockedReadPipe (s : KernelState) : Prop :=
  ∀ {tid t entry w}, tid ≠ pid1 → childExecutable s tid = some 4 →
    s.external.task? tid = some t → t.phase = .blocked entry w →
    ((Engine.syscallNumber entry.context).toNat = 0 ∨ (Engine.syscallNumber entry.context).toNat = 19) →
    ∃ id, PipeReadOf w id ∧ descriptorId s tid ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = some id

end ChildFds

structure ChildFds (s : KernelState) : Prop extends ChildFdTables s where
  readWaits : ChildFds.BlockedReadPipe s

/-! ## Consequences -/

theorem ChildStdio.pipe {fd file} (stdio : ChildStdio fd file) : ∃ pipe, file.target = .pipe pipe := by
  rcases stdio with ⟨_,_,pipe⟩ | ⟨_,_,pipe⟩ <;> exact pipe

theorem ChildCopyTarget.not_epoll {fd file} (copy : ChildCopyTarget fd file) (state : Epoll.State) :
    file.target ≠ .epoll state := by
  rcases copy with ⟨_, h | ⟨_, h⟩⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, ⟨_, h⟩, _⟩ <;>
    rw [h] <;> nofun

/-- The classification reads only the status and the target. -/
theorem ChildCopyTarget.congr {fd} {after before : OpenFile} (status : after.status = before.status)
    (target : after.target = before.target) (copy : ChildCopyTarget fd before) :
    ChildCopyTarget fd after := by
  unfold ChildCopyTarget
  rw [status, target]
  exact copy

theorem ChildEngineFile.not_socket {fd file} (held : ChildEngineFile fd file) (id : SocketId) :
    file.target ≠ .socket id := by
  rcases held with stdio | ⟨_, target | target, _⟩
  · obtain ⟨pipe, target⟩ := stdio.pipe
    rw [target]; nofun
  · rw [target]; nofun
  · rw [target]; nofun

/-- The child clause of `permittedCall` for `read` and `readv`, given the descriptor. -/
theorem ChildEngineFile.read {fd file} (held : ChildEngineFile fd file) :
    (fd = 0 ∧ ∃ pipe, file.target = .pipe pipe) ∨ fd = 1 ∨ fd = 2 ∨
      ((file.target = .file 7 ∨ file.target = .file 5) ∧ file.status.toNat % 4 = 0) := by
  rcases held with (⟨zero,_,pipe⟩ | ⟨one | two,_,_⟩) | ⟨_,target,status⟩
  · exact .inl ⟨zero, pipe⟩
  · exact .inr (.inl one)
  · exact .inr (.inr (.inl two))
  · exact .inr (.inr (.inr ⟨target, status⟩))

/-! ## Pending calls -/

/-- A pending-call reference, unbundled. -/
theorem pendingSyscall_lookup {k : KernelData} {tid : Tid} (ref : KernelData.PendingSyscall k tid) :
    k.current = some tid ∧ k.task? tid = some ref.task ∧ ref.task.phase = .syscall ref.entry := by
  refine ⟨ref.selected, TaskAt.lookup ref.toTaskAt, ?_⟩
  have saved : ref.task.phase.syscallEntry? = some ref.entry := (Option.some_get ref.pending).symm
  cases phase : ref.task.phase <;> simp [phase, Task.Phase.syscallEntry?] at saved
  rw [saved]

/-- Every pending child call has a number from one of the two lists. -/
theorem ChildCalls.pending_number {s} (calls : ChildCalls s) {tid} (child : tid ≠ pid1)
    (ref : KernelData.PendingSyscall s.external tid) :
    (Engine.syscallNumber ref.entry.context).toNat ∈ childGateNumbers ++ Llama2c.allowedNumbers := by
  by_cases engine : childExecutable s tid = some 4
  · exact List.mem_append_right _ (calls.engine.pending tid child ref engine).1.allowed
  · exact List.mem_append_left _ (calls.gate.pending tid child ref engine).allowed

/-- A pending child call is not `number` when `number` is on neither list. -/
theorem ChildCalls.pending_ne {s} (calls : ChildCalls s) {tid} (child : tid ≠ pid1)
    (ref : KernelData.PendingSyscall s.external tid) {number : BitVec 64}
    (absent : number.toNat ∉ childGateNumbers ++ Llama2c.allowedNumbers) :
    Engine.syscallNumber ref.entry.context ≠ number :=
  fun eq => absent (eq ▸ calls.pending_number child ref)

/-- The `file7` reply case: a child's only way to open a file is the engine's `open` with flags
`O_RDONLY | O_LARGEFILE` of `/m` or `/t`, and no child truncates through a descriptor. -/
def ChildCallsNoWriteOpen (s : KernelState) : Prop :=
  ∀ tid, tid ≠ pid1 → ∀ ref : KernelData.PendingSyscall s.external tid,
    Engine.syscallNumber ref.entry.context ≠ Syscalls.Files.Openat.number ∧
    Engine.syscallNumber ref.entry.context ≠ Syscalls.Files.Ftruncate.number ∧
    Engine.syscallNumber ref.entry.context ≠ 85 ∧ Engine.syscallNumber ref.entry.context ≠ 76 ∧
    Engine.syscallNumber ref.entry.context ≠ 437 ∧
    (Engine.syscallNumber ref.entry.context = Syscalls.Files.Open.number →
      childExecutable s tid = some 4 ∧
      (Engine.syscallArguments ref.entry.context).arg2 = Llama2c.openFlagsRO ∧
      Llama2c.OpenPathOk s (Engine.syscallArguments ref.entry.context).arg1)

theorem ChildCalls.noWriteOpen {s} (calls : ChildCalls s) : ChildCallsNoWriteOpen s := by
  intro tid child ref
  refine ⟨calls.pending_ne child ref (by decide +kernel), calls.pending_ne child ref (by decide +kernel),
    calls.pending_ne child ref (by decide +kernel), calls.pending_ne child ref (by decide +kernel),
    calls.pending_ne child ref (by decide +kernel), fun opening => ?_⟩
  have number : (Engine.syscallNumber ref.entry.context).toNat = Llama2c.SYS_open := by
    rw [opening]; rfl
  by_cases engine : childExecutable s tid = some 4
  · obtain ⟨entry, path⟩ := calls.engine.pending tid child ref engine
    have args := entry.args
    rw [number] at args
    exact ⟨engine, by simpa [Llama2c.argsOk, Llama2c.SYS_open, Llama2c.SYS_read,
      Llama2c.SYS_write] using args, path number⟩
  · have listed := (calls.gate.pending tid child ref engine).allowed
    rw [number] at listed
    exact absurd listed (by decide)

/-! ## Frames: what the two fields read -/

/-- The fields read only the task table and the executables of the address spaces. -/
theorem childExecutable_congr {s u : KernelState} (tasks : u.external.tasks = s.external.tasks)
    (spaces : u.external.spaces = s.external.spaces) (tid : Tid) :
    childExecutable u tid = childExecutable s tid := by
  simp only [childExecutable, KernelData.task?, KernelData.space?, tasks, spaces]

/-- A pending-call reference of the successor names a pending call of the source. -/
theorem pendingSyscall_of_tables {s u : KernelState} (tasks : u.external.tasks = s.external.tasks)
    (current : u.external.current = s.external.current) {tid : Tid}
    (ref : KernelData.PendingSyscall u.external tid) :
    ∃ old : KernelData.PendingSyscall s.external tid, old.entry = ref.entry := by
  obtain ⟨selected, found, phase⟩ := pendingSyscall_lookup ref
  obtain ⟨old, _, _, entry⟩ := pendingSyscall?_of (current ▸ selected)
    (by simpa only [KernelData.task?, tasks] using found) phase
  exact ⟨old, entry⟩

/-- lxp's `SiteFrame.refresh`, on every task: no rseq refresh is pending. -/
theorem ChildCalls.refresh {s : KernelState} (calls : ChildCalls s)
    (valid : s.external.tasksValid = true) {tid : Tid} {task : Task}
    (found : s.external.task? tid = some task) : task.rseqNotify = false := by
  have unregistered := calls.rseq tid task found
  simp only [KernelData.tasksValid, Bool.and_eq_true] at valid
  have here := List.all_eq_true.mp valid.2 (tid, task)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true] at here
  have notify := here.1.2
  cases flag : task.rseqNotify
  · rfl
  · simp [flag, unregistered] at notify

theorem ChildCalls.of_tables {s u : KernelState} (old : ChildCalls s)
    (tasks : u.external.tasks = s.external.tasks)
    (spaces : u.external.spaces = s.external.spaces)
    (backing : u.external.backing = s.external.backing)
    (current : u.external.current = s.external.current)
    (processes : u.external.processes = s.external.processes)
    (execs : u.external.pendingExecs = s.external.pendingExecs) : ChildCalls u := by
  have found {tid task} (present : u.external.task? tid = some task) :
      s.external.task? tid = some task := by simpa only [KernelData.task?, tasks] using present
  refine ⟨⟨?_, ?_, fun task present => by
      rw [childExecutable_congr tasks spaces]; exact old.gate.init task (found present),
      by rw [execs]; exact old.gate.noExec⟩, ⟨?_, ?_⟩,
    fun tid task present => old.rseq tid task (found present), ?_⟩
  rotate_left 4
  · intro tid task proc child present engine group
    rw [childExecutable_congr tasks spaces] at engine
    exact old.quiet tid task proc child (found present) engine
      (by simpa only [KernelData.process?, processes] using group)
  · intro tid child ref gate
    rw [childExecutable_congr tasks spaces] at gate
    obtain ⟨prior, entry⟩ := pendingSyscall_of_tables tasks current ref
    exact entry ▸ old.gate.pending tid child prior gate
  · intro tid task entry child present waits gate
    rw [childExecutable_congr tasks spaces] at gate
    exact old.gate.waiting tid task entry child (found present) waits gate
  · intro tid child ref engine
    rw [childExecutable_congr tasks spaces] at engine
    obtain ⟨prior, entry⟩ := pendingSyscall_of_tables tasks current ref
    obtain ⟨rules, path⟩ := old.engine.pending tid child prior engine
    rw [entry] at rules path
    refine ⟨rules, fun opening => ?_⟩
    have lookups : u.external.task? = s.external.task? := by
      funext t; simp only [KernelData.task?, tasks]
    have mapped : u.external.space? = s.external.space? := by
      funext t; simp only [KernelData.space?, spaces]
    simpa only [Llama2c.OpenPathOk, KernelData.currentSpace?, KernelData.currentTask?,
      lookups, mapped, backing, current] using path opening
  · intro tid task entry child present waits engine
    rw [childExecutable_congr tasks spaces] at engine
    exact old.engine.waiting tid task entry child (found present) waits engine

/-- The descriptor field also reads the descriptor tables, and of each open description its
target and status. `same` lets a step rewrite the payload of an epoll description. -/
theorem ChildFds.of_tables {s u : KernelState} (old : ChildFds s)
    (tasks : u.external.tasks = s.external.tasks)
    (spaces : u.external.spaces = s.external.spaces)
    (tables : u.external.fileTables = s.external.fileTables)
    (same : ∀ id after, u.external.openFiles.openFiles.get? id = some after →
      ∃ before, s.external.openFiles.openFiles.get? id = some before ∧
        after.status = before.status ∧
        ((∃ a b, after.target = .epoll a ∧ before.target = .epoll b) ∨
          after.target = before.target)) : ChildFds u := by
  have stdio {fd} {after before : OpenFile} (status : after.status = before.status)
      (target : (∃ a b, after.target = .epoll a ∧ before.target = .epoll b) ∨
        after.target = before.target) (held : ChildStdio fd before) : ChildStdio fd after := by
    rcases target with ⟨a, b, _, epoll⟩ | target
    · obtain ⟨pipe, piped⟩ := held.pipe
      rw [epoll] at piped; contradiction
    · unfold ChildStdio; rw [status, target]; exact held
  refine ⟨⟨?_, ?_, ?_, fun tid task init child found initFound => old.own tid task init child
    (by simpa only [KernelData.task?, tasks] using found)
    (by simpa only [KernelData.task?, tasks] using initFound)⟩, ?_⟩
  · intro task table fd entry found tabled slot opened
    obtain ⟨after, live⟩ := Option.isSome_iff_exists.mp opened
    obtain ⟨before, prior, _⟩ := same _ _ live
    exact old.parent task table fd entry (by simpa only [KernelData.task?, tasks] using found)
      (by simpa only [KernelData.fileTable?, tables] using tabled) slot (by rw [prior]; rfl)
  · intro tid task table fd entry file child found gate tabled slot opened
    rw [childExecutable_congr tasks spaces] at gate
    obtain ⟨before, prior, status, target⟩ := same _ _ opened
    obtain ⟨kept, copied⟩ := old.gate tid task table fd entry before child
      (by simpa only [KernelData.task?, tasks] using found) gate
      (by simpa only [KernelData.fileTable?, tables] using tabled) slot prior
    refine ⟨fun keep => stdio status target (kept keep), fun closes => ?_⟩
    rcases target with ⟨a, b, _, epoll⟩ | target
    · exact ((copied closes).not_epoll b epoll).elim
    · exact (copied closes).congr status target
  · intro tid fd file child engine held
    rw [childExecutable_congr tasks spaces] at engine
    simp only [descriptorFile?, KernelData.task?, KernelData.fileTable?, tasks, tables,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at held
    obtain ⟨task, found, table, tabled, entry, slot, opened⟩ := held
    obtain ⟨before, prior, status, target⟩ := same _ _ opened
    have priorHeld : descriptorFile? s tid fd = some before := by
      simp only [descriptorFile?, KernelData.task?, KernelData.fileTable?, Option.bind_eq_bind,
        Option.bind_eq_some_iff]
      exact ⟨task, found, table, tabled, entry, slot, prior⟩
    rcases old.engine tid fd before child engine priorHeld with held | ⟨high, files, mode⟩
    · exact .inl (stdio status target held)
    · rcases target with ⟨a, b, _, epoll⟩ | target
      · rw [epoll] at files
        rcases files with bad | bad <;> contradiction
      · exact .inr ⟨high, by rw [target]; exact files, by rw [status]; exact mode⟩
  · intro tid t entry w child engine found phase number
    rw [childExecutable_congr tasks spaces] at engine
    have prior : s.external.task? tid = some t := by
      simpa only [KernelData.task?, tasks] using found
    obtain ⟨id, pipe, slot⟩ := old.readWaits child engine prior phase number
    exact ⟨id, pipe, by simpa only [descriptorId, KernelData.task?, KernelData.fileTable?, tasks, tables] using slot⟩

/-! ## Decisions that leave the child tables alone -/

/-- A network event changes sockets and the payload of epoll descriptions only. -/
theorem network_child_tables {p s u id event es}
    (step : Engine.step p s (.network id event) = .next u es) :
    u.external.tasks = s.external.tasks ∧ u.external.spaces = s.external.spaces ∧
      u.external.backing = s.external.backing ∧ u.external.current = s.external.current ∧
      u.external.fileTables = s.external.fileTables ∧
      ∀ fd after, u.external.openFiles.openFiles.get? fd = some after →
        ∃ before, s.external.openFiles.openFiles.get? fd = some before ∧
          after.status = before.status ∧
          ((∃ a b, after.target = .epoll a ∧ before.target = .epoll b) ∨
            after.target = before.target) := by
  have view := EngineProjection.network_view step
  have tasks : u.external.tasks = s.external.tasks :=
    congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.tasks) view
  have spaces : u.external.spaces = s.external.spaces :=
    congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.spaces) view
  have backing : u.external.backing = s.external.backing :=
    congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.backing) view
  have current : u.external.current = s.external.current :=
    congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.current) view
  have tables : u.external.fileTables = s.external.fileTables :=
    congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.fileTables) view
  refine ⟨tasks, spaces, backing, current, tables, ?_⟩
  intro fd after found
  have same := congrArg (fun v : EngineProjection.EngineSocketView => v.file fd) view
  let frame (x : OpenFile) : OpenFile := match x.target.testEpoll with
    | .is _ => {x with target := .epoll {}}
    | .isNot | .unknown => x
  change (u.external.openFiles.openFiles.get? fd).map frame =
    (s.external.openFiles.openFiles.get? fd).map frame at same
  cases prior : s.external.openFiles.openFiles.get? fd with
  | none =>
    simp only [found, prior, Option.map_some, Option.map_none] at same
    contradiction
  | some before =>
    have eq : frame after = frame before :=
      Option.some.inj (by simpa only [found, prior, Option.map_some] using same)
    refine ⟨before, rfl, ?_, ?_⟩
    · have status := congrArg OpenFile.status eq
      rcases after with ⟨target, offset, flags⟩
      rcases before with ⟨target', offset', flags'⟩
      cases target <;> cases target' <;> exact status
    · rcases after with ⟨target, offset, flags⟩
      rcases before with ⟨target', offset', flags'⟩
      have targets := congrArg OpenFile.target eq
      cases target <;> cases target' <;>
        first
        | exact .inl ⟨_, _, rfl, rfl⟩
        | exact .inr targets
        | (exfalso; exact OpenTarget.noConfusion targets)

theorem ChildCalls.of_network {p s u id event es} (old : ChildCalls s)
    (step : Engine.step p s (.network id event) = .next u es) : ChildCalls u := by
  obtain ⟨tasks, spaces, backing, current, _, _⟩ := network_child_tables step
  exact old.of_tables tasks spaces backing current
    (congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.processes)
      (EngineProjection.network_view step))
    (congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.pendingExecs)
      (EngineProjection.network_view step))

theorem ChildFds.of_network {p s u id event es} (old : ChildFds s)
    (step : Engine.step p s (.network id event) = .next u es) : ChildFds u := by
  obtain ⟨tasks, spaces, _, _, tables, files⟩ := network_child_tables step
  exact old.of_tables tasks spaces tables files

/-- Every process other than init has PID 1 as its parent and init is alive, so no process is a
zombie that only an outside reaper could collect: `.reapExternal` has no accepted step. -/
theorem reapExternal_rejected {p} {s : KernelState} {pid}
    (parents : ∀ id group, s.external.process? id = some group → id ≠ .namespaceInit →
      group.parentThread = some pid1)
    (init : Pid1ProcessFacts s.external) : Engine.step p s (.reapExternal pid) = .reject := by
  apply VM.engine_reap_noExternalZombie
  intro id group found
  by_cases root : id = .namespaceInit
  · obtain ⟨live, present, _, status, _⟩ := init.group
    obtain rfl := Option.some.inj (present.symm.trans (root ▸ found))
    simp [Process.exitStatus, status]
  · simp [parents id group found root]

/-! ## Boot -/

private theorem loader_no_files {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s)
    (isFresh : LinuxLemmas.Fresh boot) (id : OpenFileId) : s.external.openFiles.openFiles.get? id = none := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build_fresh isFresh loaded
  rfl

theorem boot_no_files {b s} (loaded : sBoot installed gateElf b = some s) (id : OpenFileId) :
    s.external.openFiles.openFiles.get? id = none := by
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe, Except.toOption] at loaded
  | ok image =>
    simp only [exe, Except.toOption] at loaded
    exact loader_no_files (p := P) (exe := image) (argv := b.arguments) (envp := b.environmentOptions)
      (choice := b.choice) (cfg := _) (boot := _) loaded ⟨rfl, rfl, rfl⟩ id

private theorem loader_no_rseq {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    ∃ t, s.external.task? pid1 = some t ∧ t.rseq = none := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  exact ⟨_, rfl, rfl⟩

theorem boot_no_rseq {b s} (loaded : sBoot installed gateElf b = some s) :
    ∃ t, s.external.task? pid1 = some t ∧ t.rseq = none := by
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe, Except.toOption] at loaded
  | ok image =>
    simp only [exe, Except.toOption] at loaded
    exact loader_no_rseq (p := P) (exe := image) (argv := b.arguments) (envp := b.environmentOptions)
      (choice := b.choice) (cfg := _) (boot := _) loaded

private theorem loader_no_execs {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    s.external.pendingExecs.isEmpty = true := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  rfl

theorem boot_no_execs {b s} (loaded : sBoot installed gateElf b = some s) :
    s.external.pendingExecs.isEmpty = true := by
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe, Except.toOption] at loaded
  | ok image =>
    simp only [exe, Except.toOption] at loaded
    exact loader_no_execs (p := P) (exe := image) (argv := b.arguments) (envp := b.environmentOptions)
      (choice := b.choice) (cfg := _) (boot := _) loaded

private theorem boot_only_init {b s} (loaded : sBoot installed gateElf b = some s) {tid task}
    (found : s.external.task? tid = some task) : tid = pid1 := by
  have member := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  simpa using (ProcessDomain.boot loaded).task tid member

local macro "initPath" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.BootReferences `ProvableZdr.Gate.Proof.Files.init_path))

private theorem loader_gate {p exe argv envp cfg boot choice s minor}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s)
    (tree : boot.fileSystem = (bootRoot gateElf minor).tree) :
    childExecutable s pid1 = some 3 := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  change (match boot.fileSystem.resolve boot.fsContext _ "/init".toUTF8.toList .follow with
    | .found i m => if m.kind == .regular then some i else none | _ => none) = some 3
  rw [tree, initPath _ _ _ rfl]
  rfl

/-- At boot PID 1's executable is `/init`, inode 3 of the boot root. -/
theorem boot_gate {b s} (loaded : sBoot installed gateElf b = some s) :
    childExecutable s pid1 = some 3 := by
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe, Except.toOption] at loaded
  | ok image =>
    simp only [exe, Except.toOption] at loaded
    exact loader_gate (p := P) (exe := image) (argv := b.arguments) (envp := b.environmentOptions)
      (choice := b.choice) (cfg := _) (boot := _) (minor := b.minor) loaded rfl

theorem ChildCalls.boot {b s} (loaded : sBoot installed gateElf b = some s) : ChildCalls s := by
  have none {tid} (child : tid ≠ pid1) (ref : KernelData.PendingSyscall s.external tid) : False :=
    child (boot_only_init loaded (pendingSyscall_lookup ref).2.1)
  refine ⟨⟨fun _ child ref => (none child ref).elim,
      fun _ _ _ child found => (child (boot_only_init loaded found)).elim,
      fun _ _ => boot_gate loaded, boot_no_execs loaded⟩,
    ⟨fun _ child ref => (none child ref).elim,
      fun _ _ _ child found => (child (boot_only_init loaded found)).elim⟩, ?_,
    fun _ _ _ child found => (child (boot_only_init loaded found)).elim⟩
  intro tid task found
  obtain rfl := boot_only_init loaded found
  obtain ⟨init, present, unregistered⟩ := boot_no_rseq loaded
  obtain rfl := Option.some.inj (present.symm.trans found)
  exact unregistered

theorem ChildFds.boot {b s} (loaded : sBoot installed gateElf b = some s) : ChildFds s := by
  refine ⟨⟨?_, ?_, ?_, fun _ _ _ child found _ => (child (boot_only_init loaded found)).elim⟩, ?_⟩
  · intro _ _ _ entry _ _ _ opened
    rw [boot_no_files loaded entry.openFileId] at opened
    contradiction
  · intro _ _ _ _ _ _ child found
    exact (child (boot_only_init loaded found)).elim
  · intro tid fd file child _ held
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
    obtain ⟨_, found, _⟩ := held
    exact (child (boot_only_init loaded found)).elim
  · intro tid t e wait child _ found
    exact (child (boot_only_init loaded found)).elim


end ProvableZdr.Gate.Proof
