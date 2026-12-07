import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Init
import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupStep
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackCases
import ProvableZdr.Gate.Proof.JointHistory
import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwned
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4BlockedReply
import ProvableZdr.Gate.Proof.Machine.Extra.WaitReap
import ProvableZdr.Gate.Proof.Machine.Extra.ConnectRetryStep
import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectEdges
import ProvableZdr.Gate.Proof.Machine.Extra.TransferReblock
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReblockStep
import ProvableZdr.Gate.Proof.Machine.Extra.SleepReturn
import ProvableZdr.Gate.Proof.Machine.Extra.SeekReply
import ProvableZdr.Gate.Proof.Machine.Extra.RandomReply
import ProvableZdr.Gate.Proof.Machine.Extra.CallerReply
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReply
import ProvableZdr.Gate.Proof.Machine.Extra.KillReply
import ProvableZdr.Gate.Proof.Machine.Extra.ForkReply
import ProvableZdr.Gate.Proof.Machine.Extra.IoObligations
import ProvableZdr.Gate.Proof.Machine.Extra.IoctlReply
import ProvableZdr.Gate.Proof.Machine.Extra.MappingReply
import ProvableZdr.Gate.Proof.Machine.Extra.SocketReply
import ProvableZdr.Gate.Proof.Machine.Extra.ResumeRest
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyRest
import ProvableZdr.Gate.Proof.Machine.Extra.Schedule
import ProvableZdr.Gate.Proof.Machine.Extra.JointFacts
import ProvableZdr.Gate.Proof.Pid1Prov.MmapArguments

/-!
# `InvariantExtra`: history-indexed facts carried beside `MachineInv`

The record of `docs/gate/design/quiet-session.md` ("Component of the combined proof"). It is a
separate, unfrozen structure, so `MachineInv` (`Machine/Defs.lean`) and `Invariant`
(`Proof/Invariant.lean`) keep their frozen shapes. The single history induction carries
`Held h s := MachineInv s ∧ InvariantExtra h s` (`History.historyOfInvariant`,
`History.jointHistory`); `Machine/Invariant.lean` instantiates it.

Components (each carried in the form the induction can preserve, with the use-site forms as
projections proved here or in `Machine/ExtraDefs.lean`):
* `transfers`: `CallSetup.PriorTransfers h`, the transfer classification of every executed edge
  (boot `Coverage.transfers_boot`, step `Census.transfers_step_local`, both proved from source
  facts: the selected-run census takes the archive's `MachineInv`, not `Pid1Phase.run_census`).
* `liveFrames`, `stack`: the stack of this execution, `CallSetup.LiveFrames h s` and
  `Census.StackSwitchR12 h s`.
* `prefixRest`, `noKvmDevice`: the six `PrefixData` fields `MachineInv` does not carry, and
  `NoKvmDevice s.external`. `InvariantExtra.prefixData` assembles `PrefixData` with `MachineInv`'s
  `peerPages`, `defaultActions`, `seccomp`, `procs` waits, `pid1.settled`, `sockets`, `pid1.noKvm`.
* `pid1Calls`: the write bounds of every saved PID-1 syscall entry and wait, from issue through
  the pending state up to the reply (`Pid1Writes` is its projection); the issue-time fact is the
  separate leaf `pid1WriteBounds_at_issue` (`Machine/Extra/Pid1WriteBounds.lean`).
* `session`: `Extra.HeaderPrep`, carried at PID 1's context (live or parked) over the whole setup
  `0x400b5d → 0x400b66 → 0x400b69 → 0x400b6f`; the guarded `ReadLoopPrep` is its projection.
* `engineOccupied`: descriptors 0–2 over the engine's whole lifetime; `EngineStdio` (at a
  pending `open`) is its projection.
* `childSetup`: the pre-exec child's table and measured position from fork to `execve` or exit;
  `ChildDup2Progress` (at a pending `dup2`) is its projection.
* `pendingFork`: the issued fork's setup, carried while PID 1's `fork` is pending, so that the
  reply edge that creates the child has it (`childSetup_step`).

Each boot case is proved here. Each step is one named obligation per component
(`InvariantExtra.*_step`), except for the directly proved `transfers`, `prefixRest` and
`noKvmDevice` components. Each receives the source invariant, the source `MachineInv` and record,
the target `MachineInv`, the accepted edge and the archive of the earlier edges; none receives a
`Reached` premise. Three components also need a forward fact at one source PC, stated separately
so that the step stays inductive: `session` takes `Extra.ReadFrameEntry` (the predecessors of
`0x400b5d`), `pendingFork` takes `Extra.ForkSetupAt` (PID 1's fork site) and `pid1Calls` takes
`pid1WriteBounds_at_issue` (`Machine/Extra/Pid1WriteBounds.lean`).
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

namespace Extra

/-- PID-1 kernel-write disjointness, pointwise at the current source: the user memory the kernel
writes when it completes PID 1's selected pending syscall, or when it wakes PID 1's blocked
syscall, avoids `ProtByte h`. -/
structure Pid1Writes (h : List Edge) (s : KernelState) : Prop where
  reply : ∀ call : KernelData.PendingSyscall s.external pid1,
    s.external.current = some pid1 → s.external.pendingSyscall? pid1 = some call →
    AvoidRel.SyscallWriteDisjoint (ProtByte h) s.external
      (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
  resume : ∀ task entry wait, s.external.task? pid1 = some task → task.phase = .blocked entry wait →
    PrefixResume.WaitWriteDisjoint (ProtByte h) pid1 wait

/-- The use-site form (`Pid1Writes`, at a selected pending call or a blocked wait). -/
theorem Pid1CallWrites.writes {h s} (c : Pid1CallWrites h s) : Pid1Writes h s := by
  refine ⟨?_, c.blocked⟩
  intro call _ _
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  exact c.pending _ _ found phase

/-- Session preparation at the measured header-read arrival: when PID 1 is selected at
`0x400b6f` (just before the guarded wire read at `0x400b70`, `Contracts/Receive/MainRowsA.lean`),
the session descriptor is live, the monitor's header cursor is empty and the read registers are
set up (`0x400b5d,0x400b66,0x400b69`: R12 = RSP + 8, R13 = 8, R15 = session fd). -/
def ReadLoopPrep (h : List Edge) (s : KernelState) : Prop :=
  Control.selected s → s.RIP = 0x400b6f →
    ∃ ch : SessionFd, ch.live installed s ∧
      ReadCursor installed h s .header ((s.regValue .rsp).toNat + 8) ByteArray.empty ∧
      (s.regValue .r15 |>.setWidth 32).toNat = ch.fd ∧
      (s.regValue .r12).toNat = (s.regValue .rsp).toNat + 8 ∧
      (s.regValue .r13).toNat = 8

/-- The guarded form at `0x400b6f` is a projection of the carried one. -/
theorem HeaderPrep.readLoop {h s} (prep : HeaderPrep h s) : ReadLoopPrep h s := by
  intro sel pc
  have rip : (Machine.ThreadContext.capture s).RIP.toNat = 0x400b6f := by
    show s.RIP.toNat = 0x400b6f
    rw [pc]; rfl
  obtain ⟨ch, live, cursor, r15, _, r12, r13, _⟩ :=
    prep _ (Control.activeContext sel.1 sel.2) (by rw [rip]; decide)
  exact ⟨ch, live, cursor, r15, r12 (.inr rip), r13 rip⟩

/-- The kernel facts of `PrefixData` that `MachineInv` does not already carry. -/
structure PrefixRest (k : KernelData) : Prop where
  rseq : NoRseqData k
  noNotify : NoRseqNotify k
  noPendingExecs : k.pendingExecs.isEmpty = true
  noExecPhase : NoExecPhase k
  noStarting : NoStarting k
  bssValid : ParentBssValid k

theorem PrefixRest.ofData {k : KernelData} (pk : PrefixData k) : PrefixRest k :=
  ⟨pk.rseq, pk.noNotify, pk.noPendingExecs, pk.noExecPhase, pk.noStarting, pk.bssValid⟩

/-- `PrefixData` from `MachineInv` and the rest; each fact is carried once. -/
theorem PrefixRest.data {s : KernelState} (mi : MachineInv s) (rest : PrefixRest s.external) :
    PrefixData s.external := by
  obtain ⟨_, facts⟩ := mi.procs
  exact ⟨mi.peerPages, mi.defaultActions, mi.seccomp, rest.rseq, rest.noNotify,
    rest.noPendingExecs, rest.noExecPhase, rest.noStarting, facts.waits, mi.pid1.settled,
    mi.sockets, mi.pid1.noKvm, rest.bssValid⟩

/-! `EngineOccupied`, `ChildSetup`, `ForkSetupAt`, `ModelCursor` and their projections are in
`Machine/ExtraDefs.lean`, below the child reply handlers that consume the projections. -/

/-- What one edge does to the model inode's allocator: the reference bound moves with the
cursor (`CreateHistoryStep.bounded`), inode 7's metadata is kept and is installed by the step that
advances the cursor to 8 (`Files.ModelMetadataStep`), and the cursor moves only from 7 to 8
(the allocator clause of `OnlyModelFile`). -/
structure ModelFilesEdge (a b : KernelData) : Prop where
  bounded : Files.BoundedReferences a.fileSystem.nextFile a →
    Files.BoundedReferences b.fileSystem.nextFile b
  metadata : Files.ModelMetadataStep a.fileSystem b.fileSystem
  allocator : b.fileSystem.nextFile = a.fileSystem.nextFile ∨
    a.fileSystem.nextFile = 7 ∧ b.fileSystem.nextFile = 8

theorem ModelCursor.boot {b s} (loaded : sBoot installed gateElf b = some s) : ModelCursor s := by
  have cursor : s.external.fileSystem.nextFile = 7 :=
    (congrArg FileSystem.nextFile (Files.boot_files loaded).1).trans (Files.boot_model_absent _).1
  exact ⟨cursor ▸ Files.boot_references loaded, fun _ => cursor⟩

theorem ModelCursor.step {s u : KernelState} (cursor : ModelCursor s)
    (edge : ModelFilesEdge s.external u.external) : ModelCursor u := by
  refine ⟨edge.bounded cursor.refs, fun absent => ?_⟩
  have before : s.external.fileSystem.metadata.get? 7 = none := by
    cases lookup : s.external.fileSystem.metadata.get? 7 with
    | none => rfl
    | some md =>
      have kept := edge.metadata.retains (by rw [lookup]; rfl)
      rw [absent] at kept
      cases kept
  rcases edge.allocator with same | ⟨_, eight⟩
  · exact same.trans (cursor.absent before)
  · have installed := edge.metadata.installs (by rw [eight, cursor.absent before]; decide) eight
    rw [absent] at installed
    cases installed

end Extra

/-- The history-indexed facts carried beside `MachineInv` by the single history induction. -/
structure InvariantExtra (h : List Edge) (s : KernelState) : Prop where
  transfers : CallSetup.PriorTransfers h
  liveFrames : CallSetup.LiveFrames h s
  stack : Census.StackSwitchR12 h s
  prefixRest : Extra.PrefixRest s.external
  noKvmDevice : NoKvmDevice s.external
  pid1Calls : Extra.Pid1CallWrites h s
  session : Extra.HeaderPrep h s
  engineOccupied : Extra.EngineOccupied s
  childSetup : Extra.ChildSetup s
  pendingFork : Extra.PendingForkAt s
  childTrack : Extra.ChildTrack Extra.ChildTrack.rules h s
  modelCursor : Extra.ModelCursor s
  stop : Extra.KernelStop h s
  replay : Extra.EngineReplay h s
  /-- Every inode-7 mapping outside init's address space has a live non-init owner
  (`Fields.File7.ModelMappingOwned`), consumed by `Fields.File7` and `KernelFrame.ExitNotify.file7`. -/
  modelOwned : Fields.File7.ModelMappingOwned s.external
  pid1Frames : Sub.Pid1Stack.Pid1Frames h s
  /-- Each backing page mapped by the parent is isolated, including read-only ELF pages. -/
  parentIsolation : KernelFrame.ParentIsolation s.external
  /-- The measured boot rows, session phase and bytes before the first site transition. -/
  bootLedger : Boot.BootLedger h s
  /-- No pipe has a read end held outside the model: the pipe write pass never reaches its
  `O_DIRECT` packet gap (`PipePass.directGap`). -/
  pipesInside : Extra.PipesInside s.external
  /-- Every queue entry of a live pre-exec child is PID 1's `Info.unqueued SIGKILL`, and the child
  does not block SIGPIPE: `setresuid` never reaches its queued-signal gap. -/
  childQueues : Extra.ChildQueues s
  /-- No address space maps an ELF interpreter: PID 1's writable opens never reach
  `OpenInterpreterNoGap`'s gap. -/
  noInterpreter : Extra.NoInterpreter s.external

/-- What the single history induction carries at a state. -/
def Held (h : List Edge) (s : KernelState) : Prop := MachineInv s ∧ InvariantExtra h s

/-- The source facts of one edge: the carried facts at the source and the archive of the
strictly earlier edges. -/
structure SourceFacts (h : List Edge) (s : KernelState) : Prop where
  machine : MachineInv s
  extra : InvariantExtra h s
  past : History.EarlierAt Held h

/-- The five clauses of `EdgeFacts` that read only the source of the edge. The history step builds
them before the target `MachineInv` and hands them to the steps that follow; `complete` adds the
one clause about the target. -/
structure EdgeFactsBefore (m : Model) (e : Edge) : Prop where
  files : OnlyModelFile e
  before : EngineSocketFree e.before
  tty : ∀ t, ttyWritten e.before e.after t = []
  permitted : ∀ c, e.call = some c → permittedCall m e c
  exec : ExecStdio e

theorem EdgeFactsBefore.complete {m : Model} {e : Edge} (facts : EdgeFactsBefore m e)
    (after : EngineSocketFree e.after) : EdgeFacts m e :=
  ⟨facts.files, facts.before, after, facts.tty, facts.permitted, facts.exec⟩


/-- PID-1 kernel-write disjointness at the use sites (projection of `pid1Calls`). -/
theorem InvariantExtra.pid1Writes {h s} (x : InvariantExtra h s) : Extra.Pid1Writes h s :=
  x.pid1Calls.writes

/-- `PrefixData` at a held state. -/
theorem InvariantExtra.prefixData {h s} (mi : MachineInv s) (x : InvariantExtra h s) :
    PrefixData s.external :=
  x.prefixRest.data mi

/-- Session preparation at the header-read arrival (`0x400b6f`). -/
theorem InvariantExtra.readLoop {h s} (x : InvariantExtra h s) : Extra.ReadLoopPrep h s :=
  x.session.readLoop

namespace SourceFacts

/-- The machine invariant at the source of each edge of the history. -/
theorem prefixMachine {h s} (src : SourceFacts h s) : ∀ e ∈ h, MachineInv e.before := by
  intro e member
  obtain ⟨pre, held⟩ := History.EarlierAt.mem src.past member
  exact held.1

/-- The child source facts the reply handlers take: the projections of the carried child
components, the pending-fork descriptors from the machine archive
(`ForkHistory.forkPendingStatuses_of_prior`, sorry-free), the model inode's fresh id and the
saved `open` arguments (`Pid1Prov.pendingOpenFlagsAndPage_of_table`). -/
theorem child {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Extra.ChildSource s :=
  ⟨src.extra.childSetup.progress, src.extra.engineOccupied.stdio,
    fun call number => ForkHistory.forkPendingStatuses_of_prior inv src.machine src.prefixMachine
      call number, src.extra.modelCursor.fresh,
    fun call number => Pid1Prov.pendingOpenFlagsAndPage_of_table inv src.machine
      src.extra.transfers src.prefixMachine call number⟩

end SourceFacts

namespace InvariantExtra

/-! ## Boot -/

private theorem boot_invariant {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) : Invariant installed [] s {} := by
  obtain ⟨pc, fds⟩ := GateContract.bootEntry ok loaded
  exact empty_invariant ok loaded pc fds (Control.boot loaded) (Cleanup.boot_pid1_signals_quiet loaded)
    (boot_pid1_process loaded) (boot_noKvm loaded) (boot_low_pages ok loaded)

private theorem boot_only_pid1 {b s} (loaded : sBoot installed gateElf b = some s)
    {tid task} (found : s.external.task? tid = some task) : tid = pid1 :=
  (ProcessDomain.boot loaded).onlyTask tid task found

private theorem boot_pid1_user {b s} (loaded : sBoot installed gateElf b = some s)
    {task} (found : s.external.task? pid1 = some task) : task.phase = .user := by
  obtain ⟨_, t, found', user⟩ := boot_pid1_process loaded
  rw [found] at found'
  cases found'
  exact user

/-- The init loader starts the gate with an empty pipe table (as `Extra.PipesInside.boot`, which sits
above this module with the step). -/
private theorem boot_pipesInside {b s} (loaded : sBoot installed gateElf b = some s) :
    Extra.PipesInside s.external := by
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe, Except.toOption] at loaded
  | ok image =>
    simp only [exe, Except.toOption] at loaded
    obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
    intro id q found
    change none = some q at found
    contradiction

/-- The gate's ELF has no `PT_INTERP`, so the init loader maps no interpreter. -/
private theorem boot_noInterpreter {b s} (loaded : sBoot installed gateElf b = some s) :
    Extra.NoInterpreter s.external := by
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe, Except.toOption] at loaded
  | ok image =>
    simp only [exe, Except.toOption] at loaded
    obtain rfl := LinuxLemmas.loadInit_build_static (LinuxLemmas.gate_static exe) loaded
    intro file
    rfl

/-- Only PID 1 has a task at boot. -/
private theorem boot_childQueues {b s} (loaded : sBoot installed gateElf b = some s) :
    Extra.ChildQueues s :=
  fun _ _ child _ found _ => absurd (boot_only_pid1 loaded found) child

theorem boot {b s} (ok : BootOk installed gateElf b) (loaded : sBoot installed gateElf b = some s) :
    InvariantExtra [] s := by
  have inv := boot_invariant ok loaded
  refine ⟨Coverage.transfers_boot, LiveFrames.boot s, ?_,
    Extra.PrefixRest.ofData (PrefixData.boot ok loaded), NoKvmDevice.boot ok loaded, ?_, ?_, ?_, ?_, ?_,
    Extra.ChildTrack.boot _ _,
    Extra.ModelCursor.boot loaded,
    Extra.KernelStop.boot loaded,
    Extra.EngineReplay.boot loaded,
    KernelFrame.owned_boot loaded,
    Sub.Pid1Stack.Pid1Frames.boot ok loaded,
    KernelFrame.ParentIsolation.boot loaded,
    Boot.bootLedger_init ok loaded,
    boot_pipesInside loaded,
    boot_childQueues loaded,
    boot_noInterpreter loaded⟩
  · refine ⟨(privconst% ProvableZdr.Gate.Census.StackAligned
      ProvableZdr.Gate.Proof.Census.stackAndSwitch_boot) inv, fun _ hm _ => by simp [callStack] at hm, .inr ?_⟩
    intro above _ _ _ hsplit _
    cases above <;> simp [callStack] at hsplit
  · refine ⟨?_, ?_⟩
    · intro task entry found phase
      rw [boot_pid1_user loaded found] at phase
      cases phase
    · intro task entry wait found phase
      rw [boot_pid1_user loaded found] at phase
      cases phase
  · intro ctx hsc mem
    obtain ⟨_, t, found, _⟩ := boot_pid1_process loaded
    have user := boot_pid1_user loaded found
    have rip : ctx.RIP = s.RIP := by
      simp only [Control.scrubContext, found, user, Option.bind_eq_bind, Option.bind_some] at hsc
      revert hsc
      cases s.external.current == some pid1 <;> simp [guard, pure, bind, failure] <;>
        intro hsc <;> rw [← hsc] <;> rfl
    obtain ⟨entry, _⟩ := GateContract.bootEntry ok loaded
    rw [rip, entry] at mem
    exact absurd mem (by decide)
  · intro t task child found _ _
    exact absurd (boot_only_pid1 loaded found) child
  · intro t r child _ res
    unfold Extra.taskResume? at res
    cases ht : s.external.task? t with
    | none => simp [ht] at res
    | some task => exact absurd (boot_only_pid1 loaded ht) child
  · intro task entry found phase
    rw [boot_pid1_user loaded found] at phase
    cases phase

/-! ## Step obligations, one per component -/

section Steps
variable {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision} {u : KernelState}
  {es : List Event}

/-- A selected PID-1 run preserves the prefix directly. For every other accepted
edge, the source record supplies the write-disjointness for replies and resumes. -/
theorem prefixRest_step (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es) :
    Extra.PrefixRest u.external ∧ NoKvmDevice u.external := by
  have pk := src.extra.prefixData src.machine
  by_cases run : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, sel⟩ := run
    exact ⟨Extra.PrefixRest.ofData (prefixData_run_pid1 pk src.machine.pid1.pid1Process sel step),
      NoKvmDevice.of_run src.machine.pid1.pid1Process src.machine.defaultActions
        src.extra.noKvmDevice step⟩
  · obtain ⟨rel, device⟩ := avoidRel_nonPid1Run (Q := Extra.ProtByte h) pk src.extra.noKvmDevice
      src.machine (fun i eq sel => run ⟨i, eq, sel⟩)
      (fun _ call _ => src.extra.pid1Writes.reply call)
      (fun _ task entry wait _ => src.extra.pid1Writes.resume task entry wait) step
    exact ⟨Extra.PrefixRest.ofData (rel.prefixData pk), device⟩

/-- The header ingress supplies the prepared cursor. Within the header rows,
the child lifetime is empty, so idle edges preserve the session descriptor. -/
theorem session_step (inv : Invariant installed h s w) (src : SourceFacts h s)
    (entry : Extra.ReadFrameEntry h s) (target : MachineInv u)
    (step : Engine.step P s d = .next u es) :
    Extra.HeaderPrep (h ++ [⟨s, d, u, es⟩]) u := by
  exact Extra.session_of_no_child inv src.machine src.prefixMachine src.extra.transfers
    src.extra.session entry src.extra.childTrack.1 step

/-- Trace the fork wrapper back to its unique caller outside the child window.
The source lifetime then gives an empty process domain at the fork instruction. -/
theorem forkClear_of_source (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Extra.ForkClearAt s := by
  exact Extra.forkClear_of_history inv src.extra.transfers src.prefixMachine

/-- Kernel-stop preservation obligation. The issuing run supplies a new saved entry.
Unchanged tasks retain their entries through the history, and block, retry, delivery
and exit transport the retained resources and saved contexts. -/
theorem stop_step (selector : Extra.KernelStop.Wait4NotAnyAtIssue) (inv : Invariant installed h s w) (src : SourceFacts h s)
    (noLiveOpen : Extra.KernelStop.IoNoLiveOpen h s) (file7NoChild : Extra.KernelStop.IoFile7NoChild h s)
    (unmapped : Extra.KernelStop.PreExecUnmapped7At s)
    (apart : Extra.KernelStop.IoConnectApartAt s) (operands : Extra.KernelStop.IoBlockedOperandsAt s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es) :
    Extra.KernelStop (h ++ [⟨s, d, u, es⟩]) u := by
  cases d
  case network => exact Extra.KernelStop.network_step src.extra.stop src.machine.sockets step
  case run => exact Extra.KernelStop.run_step inv src.machine src.extra.stop src.extra.prefixRest.noStarting step
  case schedule => exact Extra.KernelStop.schedule_step src.extra.stop src.machine src.extra.prefixRest.noStarting step
  case trigger | externalPipeEnd | reapExternal => exact False.elim (KernelFrame.accepted src.machine step)
  case resume tid answers =>
    apply Extra.KernelStop.resume_of_waits src.extra.stop src.machine src.extra.prefixRest.noStarting step
    intro task entry wait found blocked otherWait otherTimer
    by_cases recorded : Extra.KernelStop.RecordedRetry s.external u.external tid task entry
    · obtain ⟨r,_,rfl⟩ := Resume.resume_cases step
      exact Extra.KernelStop.recorded_retry src.extra.stop src.extra.prefixRest.noStarting found blocked recorded
    by_cases transfer : tid = pid1 ∧ Extra.KernelStop.TransferWaitingForPeer s.external wait
    · obtain ⟨rfl,sending,it,rfl,waiting⟩ := transfer
      exact Extra.KernelStop.transfer_reblock_step src.extra.stop src.machine src.extra.prefixRest.noStarting
        found blocked waiting step
    by_cases wait4 : ∃ wanted addr usage, tid = pid1 ∧ wait = .child wanted addr usage
    · obtain ⟨wanted,addr,usage,rfl,rfl⟩ := wait4
      exact Extra.KernelStop.wait4_step inv src.machine target src.extra.stop src.extra.prefixRest.noStarting
        found blocked step
    by_cases connect : tid = pid1 ∧ ∃ file, wait = .socket (.vsock (.connect file))
    · obtain ⟨rfl,file,rfl⟩ := connect
      exact Extra.KernelStop.connect_retry_step src.extra.stop src.machine src.extra.prefixRest.noStarting
        (VsockConnect.unique_reached inv.reached src.prefixMachine) found blocked step
    by_cases engine : tid ≠ pid1 ∧ childExecutable s tid = some 4
    · exact (src.extra.replay.noWaiting Engine.prefixConfined engine.1 found engine.2 entry
        (.inl ⟨wait, blocked⟩)).elim
    · -- PID 1's pipe and vsock progress retries, and the gate copy's status write.
      exact Extra.KernelStop.transfer_retry_step inv src.machine src.extra.stop found blocked
        (Extra.KernelStop.ResumeRest.of_guards src.extra.stop src.machine found blocked otherWait otherTimer
          wait4 connect engine) step
  case reply answers =>
    cases KernelFrame.reply src.machine step with
    | @syscall tid call r pending ran done_ =>
      by_cases waitBlocked : tid = pid1 ∧ Engine.syscallNumber call.entry.context = 61 ∧
          r.outcome = .blocked
      · obtain ⟨rfl,number,blocked⟩ := waitBlocked
        exact Extra.KernelStop.blocked_wait4_reply_of_issue selector inv src.machine
          (fun _ _ _ eq => ⟨(src.past eq).1.1,(src.past eq).1.2.liveFrames,(src.past eq).1.2.stack.toSS⟩)
          src.extra.transfers src.extra.stop call number (number ▸ ran) blocked step
      by_cases reap : tid = pid1 ∧ Engine.syscallNumber call.entry.context = 61 ∧ ∃ v, r.outcome = .returns v
      · obtain ⟨rfl,number,v,returned⟩ := reap
        exact Extra.KernelStop.wait4_reply_step inv src.extra.stop src.machine src.extra.prefixRest.noStarting
          call (number ▸ ran) returned done_
      by_cases dup : Engine.syscallNumber call.entry.context = 33
      · exact Extra.KernelStop.dup2_reply_step src.extra.stop src.machine src.extra.prefixRest.noStarting
          call (dup ▸ ran) done_
      by_cases close : Engine.syscallNumber call.entry.context = 3
      · exact Extra.KernelStop.close_reply_step src.extra.stop src.machine src.extra.prefixRest.noStarting
          call (close ▸ ran) done_
      by_cases socket : Engine.syscallNumber call.entry.context = 41
      · exact Extra.KernelStop.socket_reply_step src.extra.stop src.machine src.extra.prefixRest.noStarting
          call socket (socket ▸ ran) done_
      by_cases seek : Engine.syscallNumber call.entry.context = 8
      · exact Extra.KernelStop.seek_reply_step src.extra.stop src.machine src.extra.prefixRest.noStarting call (seek ▸ ran) done_
      by_cases mapping : Engine.syscallNumber call.entry.context = 10 ∨
          Engine.syscallNumber call.entry.context = 11 ∨ Engine.syscallNumber call.entry.context = 12
      · exact Extra.KernelStop.mapping_reply_step inv src.extra.stop src.machine src.extra.prefixRest.noStarting
          call mapping ran done_
      by_cases probe : tid = pid1 ∧ Engine.syscallNumber call.entry.context = 9
      · obtain ⟨rfl,number⟩ := probe
        exact Extra.KernelStop.pid1_mmap_reply_step inv src.extra.stop src.machine src.extra.prefixRest.noStarting
          call (Pid1Prov.mmapArguments_at_reply inv src.machine src.extra.transfers src.prefixMachine call number)
          (number ▸ ran) done_
      by_cases kill : Engine.syscallNumber call.entry.context = 62
      · have init : tid = pid1 := by
          refine Classical.byContradiction (fun childTask => ?_)
          have listed := src.machine.childCalls.pending_number childTask call
          rw [kill] at listed
          exact absurd listed (by decide)
        subst tid
        exact Extra.KernelStop.kill_reply_step inv src.extra.stop src.machine src.extra.prefixRest.noStarting
          call kill (kill ▸ ran) done_
      by_cases fork : Engine.syscallNumber call.entry.context = 57
      · have init : tid = pid1 := by
          refine Classical.byContradiction (fun childTask => ?_)
          have listed := src.machine.childCalls.pending_number childTask call
          rw [fork] at listed
          exact absurd listed (by decide)
        subst tid
        exact Extra.KernelStop.fork_reply_step inv src.extra.stop src.machine src.extra.prefixRest.noStarting
          call pending fork (fork ▸ ran) done_
      by_cases ioctl : Engine.syscallNumber call.entry.context = 16
      · exact Extra.KernelStop.ioctl_reply_step inv src.extra.stop src.machine src.extra.prefixRest.noStarting
          call ioctl (ioctl ▸ ran) done_
      by_cases random : Engine.syscallNumber call.entry.context = 318
      · exact Extra.KernelStop.random_reply_step inv src.extra.stop src.machine src.extra.prefixRest.noStarting
          call (random ▸ ran) done_
      by_cases clock : Engine.syscallNumber call.entry.context = 228
      · exact Extra.KernelStop.clock_reply_step inv src.extra.stop src.machine src.extra.prefixRest.noStarting
          call (clock ▸ ran) done_
      by_cases limit : Engine.syscallNumber call.entry.context = 302
      · exact Extra.KernelStop.limit_reply_step inv src.extra.stop src.machine src.extra.prefixRest.noStarting
          call (limit ▸ ran) done_
      by_cases arch : Engine.syscallNumber call.entry.context = 158
      · exact Extra.KernelStop.startup_control_step src.extra.stop src.machine src.extra.prefixRest.noStarting
          call pending (Extra.KernelStop.arch_startup src.machine call arch) ran done_
      by_cases pipe : Engine.syscallNumber call.entry.context = 293
      · exact Extra.KernelStop.pipe_reply_step inv src.extra.stop src.machine src.extra.prefixRest.noStarting
          call (pipe ▸ ran) done_
      by_cases exitYield : Engine.syscallNumber call.entry.context = 231 ∧ answers = [.yield]
      · obtain ⟨number,rfl⟩ := exitYield
        exact Extra.KernelStop.exit_group_yield_step src.extra.stop src.machine src.extra.prefixRest.noStarting
          call number (number ▸ ran) done_
      by_cases sleep : Engine.syscallNumber call.entry.context = 230
      · exact Extra.KernelStop.sleep_reply_step src.extra.stop src.machine src.extra.prefixRest.noStarting
          call sleep (sleep ▸ ran) done_
      by_cases pause : Engine.syscallNumber call.entry.context = 34
      · exact Extra.KernelStop.pause_reply_step src.extra.stop src.machine call pause ran done_
      · by_cases plain : ∃ value grown, r.outcome = .returns value ∧
          KernelFrame.Grows s.external grown ∧ Extra.KernelStop.ReturnFrame grown r.kernel
        · obtain ⟨value,grown,returned,growth,kernel⟩ := plain
          exact Extra.KernelStop.return_grown_step src.extra.stop src.machine src.extra.prefixRest.noStarting
            call returned growth kernel done_
        · by_cases startup : Extra.KernelStop.StartupControl call.entry
          · exact Extra.KernelStop.startup_control_step src.extra.stop src.machine src.extra.prefixRest.noStarting
              call pending startup ran done_
          by_cases credentials : ∃ kind, Engine.syscallNumber call.entry.context = Extra.ChildTrack.setresNumber kind
          · obtain ⟨kind,nr⟩ := credentials
            exact Extra.KernelStop.credentials_reply_step src.extra.stop src.machine src.extra.prefixRest.noStarting
              call pending kind (nr ▸ ran) done_
          by_cases io : (Engine.syscallNumber call.entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat) ∧
              ∃ v, r.outcome = .returns v
          · obtain ⟨listed,v,returned⟩ := io
            exact Extra.KernelStop.io_return_reply_from_source inv src.extra.stop src.machine src.extra.prefixRest.noStarting
              ⟨src.extra.pid1Frames.2.2.2.2, src.extra.modelCursor, src.extra.childTrack,
                src.prefixMachine, src.extra.modelOwned, noLiveOpen, file7NoChild⟩
              Extra.KernelStop.ioReplyFrames Extra.KernelStop.ioFileSystem unmapped
              apart call pending listed ran returned done_
          by_cases ioBlocked : (Engine.syscallNumber call.entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat) ∧
              r.outcome = .blocked
          · obtain ⟨listed,blocked⟩ := ioBlocked
            exact Extra.KernelStop.io_blocked_reply_from_source inv src.extra.stop src.machine target
              ⟨src.extra.pid1Frames.2.2.2.2, src.extra.modelCursor, src.extra.childTrack,
                src.prefixMachine, src.extra.modelOwned, noLiveOpen, file7NoChild⟩
              Extra.KernelStop.ioReplyFrames Extra.KernelStop.ioFileSystem unmapped
              apart operands call pending listed ran blocked done_
          by_cases connect : Engine.syscallNumber call.entry.context = 42
          · have init : tid = pid1 := by
              refine Classical.byContradiction (fun childTask => ?_)
              have listed := src.machine.childCalls.pending_number childTask call
              rw [connect] at listed
              exact absurd listed (by decide)
            subst tid
            exact Extra.KernelStop.connect_reply inv src.extra.stop src.machine src.extra.prefixRest.noStarting
              target Extra.KernelStop.connectReplyFrames Extra.KernelStop.connectBlockedOperands call pending
              connect (connect ▸ ran) done_
          · -- execve, the non-yield exit_group, the engine's mmap, and I/O ending in `.exits`
            -- (a SIGPIPE write).
            exact Extra.KernelStop.reply_rest_step inv src.extra.stop src.machine target
              src.extra.prefixRest.noStarting (src.extra.prefixData src.machine)
              ⟨src.extra.pid1Frames.2.2.2.2, src.extra.modelCursor, src.extra.childTrack,
                src.prefixMachine, src.extra.modelOwned, noLiveOpen, file7NoChild⟩
              call pending ran
              (Extra.KernelStop.ReplyRest.of_guards src.machine call waitBlocked reap dup close socket seek
                mapping probe kill fork ioctl random clock limit arch pipe exitYield sleep pause startup
                credentials io ioBlocked connect) done_
    | @exit tid task work r current found phase ran done_ =>
      cases stage : work.stage with
      | cleanup =>
        exact Extra.KernelStop.exit_cleanup_step inv src.machine src.extra.stop
          src.extra.prefixRest.noStarting current found phase stage ran done_
      | notify => exact Extra.KernelStop.exit_notify_step src.machine target src.extra.stop current found phase stage ran done_
      | release => exact Extra.KernelStop.exit_release_step src.extra.stop src.machine current found phase stage ran done_
    | start current found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim

/-- Model-mapping ownership survives every accepted edge. Combines `Fields.File7.owned_network`,
`grows_owned` (`KernelFrame.Grows`), `Start.owned`, `ExitRelease.owned`, `release_step_owned`,
the run/schedule/resume frames, the engine's own `mmap` of `/m`, the fork copy, and `exec`. -/
theorem modelOwned_step (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es) :
    Fields.File7.ModelMappingOwned u.external := by
  exact Sub.KfFields.modelOwned_step inv src.machine src.extra.modelOwned step

end Steps

end InvariantExtra

end ProvableZdr.Gate.Proof
