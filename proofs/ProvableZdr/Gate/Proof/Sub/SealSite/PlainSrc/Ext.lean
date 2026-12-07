import ProvableZdr.Gate.Census.FastSite
import ProvableZdr.Gate.LinuxLemmas.PipeRead
import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Census.Rows.F400330
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Census.Rows.F406720
import ProvableZdr.Gate.Contracts.CallSetup.BlockCrypto
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherRun
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.Contracts.CallSetup.LastArrival
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame
import ProvableZdr.Gate.Contracts.CallSetup.PhaseArgCode
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Contracts.CallSetup.RetCensus
import ProvableZdr.Gate.Contracts.CallSetup.RetStep
import ProvableZdr.Gate.Contracts.CallSetup.VisibleHistory
import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch
import ProvableZdr.Gate.Contracts.Cleanup.ForkHistory
import ProvableZdr.Gate.Contracts.Cleanup.ReleaseTurn
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.Contracts.Coverage.KernelWalk
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.StackOwn
import ProvableZdr.Gate.Contracts.Launch.ForkUserFresh
import ProvableZdr.Gate.Contracts.Launch.SyscallEntry
import ProvableZdr.Gate.Contracts.Receive.LoadBlock
import ProvableZdr.Gate.Contracts.Receive.LoadMonitor
import ProvableZdr.Gate.Contracts.Receive.LoadSym
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Contracts.Receive.WrapperReplyKernel
import ProvableZdr.Gate.Contracts.Reply.ReceivedPrefix
import ProvableZdr.Gate.Contracts.Reply.ReleaseQuiet
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.Reply.SessionStage
import ProvableZdr.Gate.Contracts.Sink.ResumeEdge
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.Contracts.Wire.AttestPublicBytes
import ProvableZdr.Gate.Contracts.Wire.ClassifiedDecision
import ProvableZdr.Gate.Contracts.Wire.Frames
import ProvableZdr.Gate.Contracts.Wire.ReadFrameControl
import ProvableZdr.Gate.Contracts.Wire.ReadFrameReply
import ProvableZdr.Gate.Contracts.Wire.ReadReply
import ProvableZdr.Gate.Contracts.Wire.ReadWaitChildFrame
import ProvableZdr.Gate.Contracts.Wire.WrapperReturn
import ProvableZdr.Gate.Contracts.Wire.WritePendingDelay
import ProvableZdr.Gate.Contracts.Wire.WriteReplySelection
import ProvableZdr.Gate.Proof.CrossTask
import ProvableZdr.Gate.Proof.FaithfulPrefix
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Proof.Machine.BlockedSend
import ProvableZdr.Gate.Proof.Machine.EngineOccupied
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.Extra.BlockPause
import ProvableZdr.Gate.Proof.Machine.Extra.BlockedOperands
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecStdio
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterPrefix
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRunProgress
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackTrap
import ProvableZdr.Gate.Proof.Machine.Extra.ExitNotify
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReply
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadFinish
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteInterrupt
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteStop
import ProvableZdr.Gate.Proof.Machine.Extra.ReceiveStop
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe
import ProvableZdr.Gate.Proof.Machine.Extra.ResumeSafe
import ProvableZdr.Gate.Proof.Machine.Extra.RetryNormal
import ProvableZdr.Gate.Proof.Machine.Extra.ScheduleSafe
import ProvableZdr.Gate.Proof.Machine.Extra.SendStop
import ProvableZdr.Gate.Proof.Machine.Extra.StartupReplies
import ProvableZdr.Gate.Proof.Machine.Extra.WaitFormation
import ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket
import ProvableZdr.Gate.Proof.Machine.Extra.WaitRetry
import ProvableZdr.Gate.Proof.Machine.Extra.WaitScanStep
import ProvableZdr.Gate.Proof.Machine.Fields.ChildCallSteps
import ProvableZdr.Gate.Proof.Machine.Fields.ChildFds
import ProvableZdr.Gate.Proof.Machine.Fields.DefaultActions
import ProvableZdr.Gate.Proof.Machine.Fields.EngineSockets
import ProvableZdr.Gate.Proof.Machine.Fields.Fds.Steps
import ProvableZdr.Gate.Proof.Machine.Fields.File7.Steps
import ProvableZdr.Gate.Proof.Machine.Fields.IoctlPending
import ProvableZdr.Gate.Proof.Machine.Fields.Masks
import ProvableZdr.Gate.Proof.Machine.Fields.PeerPages
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1Ctx
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1Stack
import ProvableZdr.Gate.Proof.Machine.Fields.Procs
import ProvableZdr.Gate.Proof.Machine.Fields.Seccomp
import ProvableZdr.Gate.Proof.Machine.Fields.Sockets
import ProvableZdr.Gate.Proof.Machine.Fields.Timers
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkDescriptors
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.ModelFiles
import ProvableZdr.Gate.Proof.Machine.ParentFrame
import ProvableZdr.Gate.Proof.Machine.Pid1Calls
import ProvableZdr.Gate.Proof.Machine.Quiet.RestAttempt
import ProvableZdr.Gate.Proof.Machine.Quiet.RestKill
import ProvableZdr.Gate.Proof.Machine.Quiet.RestLifetime
import ProvableZdr.Gate.Proof.Machine.Quiet.RestMachine
import ProvableZdr.Gate.Proof.Machine.Quiet.RestNetwork
import ProvableZdr.Gate.Proof.Machine.Quiet.RestOverflow
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Clock
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Pipes
import ProvableZdr.Gate.Proof.Machine.Quiet.RestWire
import ProvableZdr.Gate.Proof.Machine.Quiet.RunSafe
import ProvableZdr.Gate.Proof.Machine.Quiet.UnixStreamWait
import ProvableZdr.Gate.Proof.Machine.QuietCount
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.TransferCoverage
import ProvableZdr.Gate.Proof.Pid1Prov.CleanupReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.ForkIssue
import ProvableZdr.Gate.Proof.Pid1Prov.IncomingChild
import ProvableZdr.Gate.Proof.Pid1Prov.IssueAll
import ProvableZdr.Gate.Proof.Pid1Prov.KillReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.MemsetReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransferSource
import ProvableZdr.Gate.Proof.Pid1Prov.ReadReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.Wait4Selector
import ProvableZdr.Gate.Proof.QuietCore
import ProvableZdr.Gate.Proof.ReadOutcome
import ProvableZdr.Gate.Proof.ReadySealHistory
import ProvableZdr.Gate.Proof.ReceiveChunks
import ProvableZdr.Gate.Proof.RecordedContext
import ProvableZdr.Gate.Proof.SegmentLayout
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.CatalogFull
import ProvableZdr.Gate.Proof.Sub.ChildEngineCalls.FileReply
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsRetry
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationAt
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationClosed
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.OtherFileRows
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReplyOtherPermitted
import ProvableZdr.Gate.Proof.Sub.ChildSetup.Step
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthSrc
import ProvableZdr.Gate.Proof.Sub.Kept.ChildArmCore
import ProvableZdr.Gate.Proof.Sub.Kept.ChildArmDefs
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.Edge
import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Sub.Kept.ForkRows
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Kept.OtherArmsCore
import ProvableZdr.Gate.Proof.Sub.Kept.OtherArmsRow
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400980P2
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSitesSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore
import ProvableZdr.Gate.Proof.Sub.KfFields.CallsReplyHistory
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntrySource
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PassiveWait
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PeerKernel
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeCopy
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeRetry
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostFork
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadReply
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Resume
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.SleepResume
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.SleepStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitKindsCore
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitPeers
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitStatus
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WrapperStorage
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkPointwise
import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSignals
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriterCatalog
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadEdgeCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadPhase
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WipeCallRow
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Observe
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Source
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.NonRun
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspAt
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RunStack
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.StackSource
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunHistory
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger
import ProvableZdr.Gate.Proof.Sub.Port.HeartbeatWriteSource
import ProvableZdr.Gate.Proof.Sub.ReadParts.BlockedSession
import ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolAttempts
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadEntryFacts
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadFrameAt
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadFrameLayout
import ProvableZdr.Gate.Proof.Sub.ReadParts.WireReadBytes
import ProvableZdr.Gate.Proof.Sub.SealSite.CallSite
import ProvableZdr.Gate.Proof.Sub.SealSite.Deadline
import ProvableZdr.Gate.Proof.Sub.SealSite.DocSize
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.SealSite.Registers
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseDeadline
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseMonitor
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseRows
import ProvableZdr.Gate.Proof.Sub.SealSite.SendKept
import ProvableZdr.Gate.Proof.Sub.SealSite.SendRowsClosed
import ProvableZdr.Gate.Proof.Sub.SealSite.SleepResult
import ProvableZdr.Gate.Proof.Successor
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P1
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P08
import ProvableZdr.Gate.Proof.WriteHistory

/-! # Clean copies of the declarations the reply-plaintext route takes from modules that import
`HistoryInduction` (generated by `gen.py`)

Each declaration `B.x` below is a copy of `B.x` from the module named in its section header, renamed
`B.Src.x`, with `Invariant installed` replaced by `InvSrc`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Phase.Src end ProvableZdr.Gate.Proof.Pid1Entries.Phase.Src
namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Src end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Src
namespace ProvableZdr.Gate.Proof.Sub.SealSite.Src end ProvableZdr.Gate.Proof.Sub.SealSite.Src

/-! ## From `ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyStorage` -/
section
namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Receive ProvableZdr.Gate.Proof.Receive
/-- A scalar copy into the launch buffers can change their backing bytes. The mappings,
allocator and inode pages are preserved, as are all bytes on pages outside PID 1's BSS. -/
structure CopyMemory (before after : KernelData) : Prop where
  spaces : after.spaces = before.spaces
  cursor : after.backing.nextPage = before.backing.nextPage
  files : after.fileSystem = before.fileSystem
  outside : ∀ p, (∀ sp, before.space? ⟨0⟩ = some sp → ∀ a, Pid1BssAddress a →
    VM.backingPage sp a ≠ some p) → ∀ off < BackingStore.pageSize, after.backing.read p off = before.backing.read p off

theorem CopyMemory.same {k u : KernelData} (spaces : u.spaces = k.spaces) (back : u.backing = k.backing)
    (files : u.fileSystem = k.fileSystem) : CopyMemory k u := by
  refine ⟨spaces,congrArg BackingStore.nextPage back,files,?_⟩
  intro p _ off _; rw [back]

theorem CopyMemory.trans {k u v} (first : CopyMemory k u) (last : CopyMemory u v) : CopyMemory k v := by
  refine ⟨last.spaces.trans first.spaces,last.cursor.trans first.cursor,last.files.trans first.files,?_⟩
  intro p away n bound
  exact (last.outside p (fun sp row => away sp (by simpa only [KernelData.space?,first.spaces] using row)) n bound).trans
    (first.outside p away n bound)

theorem CopyMemory.copy {k u : KernelData} {a bytes} (ready : BssSpaceReady k)
    (inside : ∀ i < bytes.length, Pid1BssAddress (a+i)) (copy : k.copyToUser a bytes = some u) : CopyMemory k u := by
  obtain ⟨rel,_,_⟩ := ReadParts.bss_copyToUser_krel (buf := a) (count := bytes.length) ready copy inside
    (fun i bound => ⟨i,bound,rfl⟩)
  exact ⟨rel.bss.spaces,rel.bss.nextPage,rel.bss.fileSystem,rel.extra.bssPages⟩

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Src
end

/-! ## From `ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyRun` -/
section
namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts
/-- Successful execution satisfies the postcondition. Failure cannot restart the
handler on a newly grown stack. -/
def CopyRun {α : Type} (c : Context) (a : SysM α) (post : α → Context → Prop) : Prop :=
  match a.run c with
  | .ok (v,after) => post v after
  | .error stop => ∀ id st n rem, stop ≠ .input (.grewStack id st n rem)

theorem CopyRun.ok {α} {c a post} (proved : @CopyRun α c a post) {v last}
    (actual : a.run c = .ok (v,last)) : post v last := by simpa only [CopyRun,actual] using proved

theorem CopyRun.no_growth {α} {c a post} (proved : @CopyRun α c a post) {id st n left} :
    a.run c ≠ .error (.input (.grewStack id st n left)) := by
  intro actual
  simp only [CopyRun,actual] at proved
  exact proved _ _ _ _ rfl

theorem CopyRun.of_result {α} {c m post}
    (ng : ∀ id st n left, m.run c ≠ .error (.input (.grewStack id st n left)))
    (done_ : ∀ v last, m.run c = .ok (v,last) → post v last) : @CopyRun α c m post := by
  unfold CopyRun
  cases run : m.run c with
  | error err => rintro id st n left rfl; exact ng _ _ _ _ run
  | ok p => exact done_ _ _ run

theorem CopyRun.bind {α β} {c : Context} {m : SysM α} {f : α → SysM β} {post}
    (before : CopyRun c m (fun x mid => CopyRun mid (f x) post)) : CopyRun c (m >>= f) post := by
  unfold CopyRun at before ⊢
  rw [StateT.run_bind]
  cases run : m.run c <;> simp only [run] at before
  · exact before
  · exact before

theorem CopyRun.after_ok {α β} {c mid : Context} {m : SysM α} {f : α → SysM β} {x post}
    (first : m.run c = .ok (x,mid)) (rest : CopyRun mid (f x) post) : CopyRun c (m >>= f) post := by
  apply CopyRun.bind
  simpa only [CopyRun,first] using rest

theorem CopyRun.then_do {α β} {c : Context} {m : SysM α} {f : α → SysM β} {pred post}
    (first : CopyRun c m pred) (next : ∀ v mid, pred v mid → CopyRun mid (f v) post) :
    CopyRun c (m >>= f) post := by
  apply CopyRun.bind
  unfold CopyRun at first ⊢
  cases ran : m.run c with
  | error e => simpa only [ran] using first
  | ok pair =>
    rw [ran] at first
    exact next pair.1 pair.2 first

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Src
end

/-! ## From `ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyReply` -/
section
namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts
/-- An accepted retry wrapper with an accessible buffer runs the native handler on
the original kernel. Only the retry bookkeeping is local to the wrapper. -/
theorem first_run_of_no_growth {α} {m : SysM α} {c last : Context} {v}
    (safe : ∀ i st n rem, m.run {c with failedGrowths := some []} ≠ .error (.input (.grewStack i st n rem)))
    (done_ : (growingStacks m).run c = .ok (v,last)) :
    ∃ mid, m.run {c with failedGrowths := some []} = .ok (v,mid) ∧ last.kernel = mid.kernel := by
  cases ran : m.run {c with failedGrowths := some []} with
  | error err =>
    have quiet : ∀ i st n rem, err ≠ .input (.grewStack i st n rem) := by
      rintro i st n rem rfl; exact safe i st n rem ran
    rw [VM.growingStacks_run_error _ c err ran quiet] at done_
    contradiction
  | ok value =>
    obtain ⟨a,mid⟩ := value
    rw [VM.growingStacks_run_ok _ c mid a ran] at done_
    cases done_
    exact ⟨mid,rfl,rfl⟩

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Src
end

/-! ## From `ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeStorage` -/
section
namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Contracts Receive ProvableZdr.Gate.Proof.Receive
/-- The scalar user buffer is in the gate's writable, private ELF segment. -/
def ReadSpan (a n : Nat) : Prop :=
  a + n ≤ AddressSpace.userAddressLimit ∧ ∀ i < n, Pid1BssAddress (a+i)

theorem ReadSpan.prefix {a m n} (span : ReadSpan a n) (bound : m ≤ n) : ReadSpan a m :=
  ⟨by have := span.1; omega,fun i hi => span.2 i (Nat.lt_of_lt_of_le hi bound)⟩

structure ReadStorage (k u : KernelData) : Prop where
  memory : CopyMemory k u
  clean : VM.NoKvm k → VM.NoKvm u

theorem ReadStorage.same (k : KernelData) : ReadStorage k k := ⟨.same rfl rfl rfl,id⟩

theorem counted_storage {ctx : Context} {a len : Nat} {bytes : List UInt8}
    (ready : BssSpaceReady ctx.kernel) (span : ReadSpan a len) (fits : bytes.length ≤ len) :
    CopyRun ctx (Contracts.Sink.scatterRead [⟨a,len⟩] bytes) (fun _ last => ReadStorage ctx.kernel last.kernel) := by
  apply CopyRun.of_result
  · intro i st n rem failed
    exact (privconst% ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel ProvableZdr.Gate.Proof.ReadParts.scatter_bss_no_grewStack)
      ready fits span.2 failed
  · intro used last done_
    rcases scalar_copy_count fits span.1 done_ with ⟨_,_,same⟩ | ⟨le,copy⟩
    · rw [same]; exact .same _
    · have kept := (Attempt.copyToUser_frame copy).1
      apply ReadStorage.mk
      · apply CopyMemory.copy ready _ copy
        intro i hi
        have size := List.length_take_le used bytes
        exact span.2 i (by omega)
      · intro clean
        exact ⟨fun i f hit => clean.files i f (kept.openFiles ▸ hit),kept.kvm ▸ clean.vms⟩

theorem block_storage {c : Context} {t en} (ready : BssSpaceReady c.kernel)
    (found : c.kernel.task? pid1 = some t) (pending : t.phase = .syscall en) (w : Wait) :
    CopyRun c (block w) (fun _ last => ReadStorage c.kernel last.kernel) := by
  simp [CopyRun,block,getSyscallEntry,modifyCurrentTask,getCurrentTask,getCurrent,modifyKernel,setKernel,
    KernelData.currentTask?,ready.cur,found,pending,bind,StateT.bind,StateT.run,pure,StateT.pure,
    get,getThe,MonadStateOf.get,StateT.get,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,
    Except.bind,Except.pure]
  exact ⟨.same rfl rfl rfl,fun clean => ⟨clean.files,clean.vms⟩⟩

set_option quotPrecheck false in
local notation "Pass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
set_option quotPrecheck false in
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf
theorem pipe_pass_storage {ctx : Context} {task en} (ready : BssSpaceReady ctx.kernel)
    (found : ctx.kernel.task? pid1 = some task) (pending : task.phase = .syscall en)
    (file opened id a len first) (span : ReadSpan a len) :
    CopyRun ctx (Pass file opened id [⟨a,len⟩] len first) (fun _ last => ReadStorage ctx.kernel last.kernel) := by
  rw [LinuxLemmas.PipeRead.readPass_eq]
  change CopyRun ctx (PipeOf id >>= _) _
  cases atPipe : ctx.kernel.pipe? id with
  | none =>
    unfold CopyRun
    rw [StateT.run_bind,(privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_absent) ctx atPipe]
    intros _ _ _ _ eq; cases eq
  | some p =>
    apply CopyRun.after_ok ((privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_found) ctx atPipe)
    cases empty : p.isEmpty with
    | true =>
      simp only [ite_true]
      apply CopyRun.after_ok (m := (get : SysM Context)) (show (get : SysM Context).run ctx = .ok (ctx,ctx) from rfl)
      split
      · exact ReadStorage.same _
      · split
        · intros _ _ _ _ eq; cases eq
        · exact block_storage ready found pending _
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      apply CopyRun.then_do (counted_storage ready span (by simp [Pipe.peek,Nat.min_le_left]))
      intro copied after stored
      try dsimp only
      split <;> split
      all_goals
        refine ⟨stored.memory.trans (.same rfl rfl rfl),?_⟩
        intro clean
        have base := stored.clean clean
        let updated := {after.kernel with pipes := after.kernel.pipes.insert id (p.consume (p.consumedLength len copied))}
        have clean0 : VM.NoKvm updated := ⟨base.files,base.vms⟩
        first
        | exact clean0
        | exact VM.noKvm_mapEpolls (k := updated) clean0 _
        | exact VM.noKvm_mapEpolls (VM.noKvm_mapEpolls (k := updated) clean0 _) _

theorem issued_pipe_storage {c : Context} {t en} (ready : BssSpaceReady c.kernel)
    (found : c.kernel.task? pid1 = some t) (pending : t.phase = .syscall en)
    (file opened id) (addr count : BitVec 64) (span : ReadSpan addr.toNat count.toNat) :
    CopyRun c (Pipe.read file opened id addr count) (fun _ last => ReadStorage c.kernel last.kernel) := by
  let len := min count.toNat maxRwCount
  change CopyRun c (if len == 0 then pure _ else PipeOf id >>= _) _
  split
  · exact ReadStorage.same _
  · cases row : c.kernel.pipe? id with
    | none =>
      unfold CopyRun
      rw [StateT.run_bind,(privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_absent) c row]
      intros _ _ _ _ eq; cases eq
    | some p =>
      apply CopyRun.after_ok ((privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_found) c row)
      apply CopyRun.after_ok (m := (get : SysM Context)) (show (get : SysM Context).run c = .ok (c,c) from rfl)
      split
      · exact ReadStorage.same _
      · exact pipe_pass_storage ready found pending _ _ _ _ _ _ (span.prefix (Nat.min_le_left _ _))

theorem resuming_pipe_storage {c : Context} {t en} (ready : BssSpaceReady c.kernel)
    (found : c.kernel.task? pid1 = some t) (pending : t.phase = .syscall en)
    (file opened id) (fileAt : c.kernel.openFiles.openFiles.get? file = some opened) (pipe : opened.target = .pipe id)
    (a len : Nat) (span : ReadSpan a len) :
    CopyRun c (Pipe.resumeRead file [⟨a,len⟩] len) (fun _ last => ReadStorage c.kernel last.kernel) := by
  unfold Pipe.resumeRead
  apply CopyRun.after_ok (Extra.KernelStop.held_pipe_run fileAt pipe)
  exact pipe_pass_storage ready found pending _ _ _ _ _ _ span

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Src
end

/-! ## From `ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadReplyStorage` -/
section
namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Contracts Receive ProvableZdr.Gate.Proof.Receive
open Pid1OpenSites.Launch
theorem continue_run {α β} {c : Context} {m : SysM α} {f : α → SysM β} {post}
    (safe : ∀ id st n rem, m.run c ≠ .error (.input (.grewStack id st n rem)))
    (next : ∀ v mid, m.run c = .ok (v,mid) → CopyRun mid (f v) post) : CopyRun c (m >>= f) post :=
  CopyRun.bind (CopyRun.of_result safe next)

/-- Descriptor checks either return an error before touching memory or select the
pipe's measured scalar iterator. -/
theorem read_native_storage {c : Context} {t en} (ready : BssSpaceReady c.kernel)
    (found : c.kernel.task? pid1 = some t) (pending : t.phase = .syscall en) (args : Read.Arguments)
    (pipe : Nsm.PipeFd args.descriptor.toNat c.kernel) (span : ReadSpan args.buffer.toNat args.count.toNat) :
    CopyRun c (Read.execute args) (fun _ last => ReadStorage c.kernel last.kernel) := by
  unfold Read.execute
  apply CopyRun.after_ok (m := (get : SysM Context)) (show (get : SysM Context).run c = .ok (c,c) from rfl)
  dsimp only
  apply continue_run
  · intro _ _ _ _ bad
    unfold getFileTable at bad
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at bad
    split at bad <;> cases bad
  intro table c1 tableRun
  obtain ⟨rfl,tableAt⟩ := Transfers.run_getFileTable tableRun
  apply continue_run
  · intro _ _ _ _ bad
    unfold getAddressSpace at bad
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at bad
    split at bad <;> cases bad
  intro space c2 spaceRun
  apply continue_run
  · intro _ _ _ _ bad
    unfold descriptorContext? at bad
    repeat' first | cases bad | split at bad
  intro d c3 fdRun
  have same := (Walk.Reads.descriptor _ _ _ fdRun).trans (Walk.Reads.space spaceRun)
  cases d with
  | none =>
    exact ⟨.same (congrArg KernelData.spaces same) (congrArg KernelData.backing same) (congrArg KernelData.fileSystem same),same ▸ id⟩
  | some d =>
    have fd := Transfers.run_descriptorContext fdRun
    obtain ⟨p,target⟩ := pipe table d.entry d.openFile tableAt (fd ▸ d.descriptorPresent) d.openFilePresent
    apply continue_run
    · exact fun _ _ _ _ => (privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers ProvableZdr.Gate.Proof.PrefixTransfers.checkRead_no_grew) _ _ _ _
    intro check m checked
    have hm := (Transfers.checkedRead _ _ _ _ checked).trans same
    cases check with
    | error err =>
      exact ⟨.same (congrArg KernelData.spaces hm) (congrArg KernelData.backing hm) (congrArg KernelData.fileSystem hm),hm ▸ id⟩
    | ok valid =>
      change CopyRun m (FileOperations.read d space args.buffer args.count valid) _
      unfold FileOperations.read
      split <;> first
        | (rename_i alternative; rw [target] at alternative; contradiction)
        | (simpa only [hm] using (issued_pipe_storage (c := m) (hm ▸ ready) (hm ▸ found) pending d.entry.openFileId d.openFile _ _ _ span))
        | contradiction

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Src
end

/-! ## From `ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadRanges` -/
section
namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Src
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs X86.UserProcess
open CallSetup Census Census.Prov Pid1Prov Pid1OpenSites.Launch Receive ProvableZdr.Gate.Proof.Receive
abbrev IssueSpan (s : KernelState) :=
  let args := Engine.syscallArguments (ThreadContext.capture s)
  ReadSpan args.arg2.toNat args.arg3.toNat

/-- The existing operand required by the variable reply-record read. -/
def OutputSpill : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x405753 → memLoad s.external 0x447b98 64 = 0x5510f1

theorem span_of_bounds {a len : Nat} (lo : 0x408000 ≤ a) (hi : a + len ≤ 0x408000 + 0x14c728) :
    ReadSpan a len := by
  refine ⟨by change a + len ≤ 2^47 - 4096; omega,?_⟩
  intro j hj
  unfold Pid1BssAddress
  omega

theorem wire_span {h s w} (inv : InvSrc h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce) (caller : wireReadCaller h) : IssueSpan s := by
  have past : PriorTransfers h := src.extra.transfers
  have machines : ∀ e ∈ h, MachineInv e.before := src.prefixMachine
  have archive := sourceFrameArchive src
  let wrapper := (0x4000ce,Wrappers.pre4000ce)
  obtain ⟨_,⟨f,head,_,_,_,keep⟩,values⟩ :=
    callerAtIssue (b := wrapper) (by decide +kernel) (by decide) inv.toInvariant past machines on (by rw [pc]; rfl)
  obtain ⟨_,top,which⟩ := caller
  cases Option.some.inj (top.symm.trans head)
  have main : f.edge.before.RIP.toNat ∈ [0x400ab7,0x4009e9,0x400a4b,0x400b79,0x400ceb] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ which))
  obtain ⟨g,stack,slot,root,rsp⟩ := mainCallerFrames inv.toInvariant past archive head main
  obtain ⟨pre,_,prior,_,_,sel,_,frames⟩ :=
    (privconst% ProvableZdr.Gate.Census.Prov.CleanupFrames ProvableZdr.Gate.Proof.Census.Prov.beforeCaller)
      inv.toInvariant past archive head
  have present : pre ≠ [] := by intro eq; rw [stack,eq] at frames; cases frames
  have side : ∃ header : Bool, f.edge.before.RIP.toNat = if header then ReleasePC.headerRead else ReleasePC.bodyRead := by
    rcases List.mem_cons.mp which with h | b
    · exact ⟨true,h⟩
    · exact ⟨false,List.mem_singleton.mp b⟩
  obtain ⟨header,pos⟩ := side
  have inLoop : f.edge.before.RIP.toNat ∈ (if header then [ReleasePC.headerLoop,ReleasePC.headerRead]
      else [ReleasePC.bodyLoop,ReleasePC.bodyRead]) := by cases header <;> rw [pos] <;> decide
  obtain ⟨part,base,copied,ch,partPC,cur,_,baseAt,_,args⟩ :=
    (prior.endpoint.refined.wire present).readLoop header sel inLoop
  obtain ⟨_,ptr,len⟩ := args (pos.trans partPC.symm)
  have si : s.regValue .rsi = f.edge.before.regValue .rsi := (values .rsi).trans (keep .rsi (by decide))
  have dx : s.regValue .rdx = f.edge.before.regValue .rdx := (values .rdx).trans (keep .rdx (by decide))
  change ReadSpan (s.regValue .rsi).toNat (s.regValue .rdx).toNat
  rw [si,dx,ptr,len]
  have remaining := cur.remaining
  cases part with
  | header =>
    change base = (f.edge.before.regValue .rsp).toNat + 8 at baseAt
    rw [rsp] at baseAt
    change base = 0x44bfa8 at baseAt
    subst base
    change copied.size < 8 at remaining
    change ReadSpan (0x44bfa8 + copied.size) (8 - copied.size)
    apply span_of_bounds <;> omega
  | body t n =>
    change base = 0x4510c0 at baseAt
    subst base
    have limit := ReadParts.lengthOk_bound (cur.header t n rfl).1
    change copied.size < n at remaining
    change ReadSpan (0x4510c0 + copied.size) (n - copied.size)
    apply span_of_bounds <;> omega

theorem fixed_span {h s w} (inv : InvSrc h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat ∈ [0x4005ab,0x400a4b,0x4038d7,0x403954]) :
    IssueSpan s := by
  unfold IssueSpan
  dsimp only
  obtain ⟨f,head,_,ptr,len⟩ := readArguments_at_issue inv.toInvariant src.extra.transfers src.prefixMachine on pc
  obtain ⟨g,other,which⟩ := caller
  cases Option.some.inj (other.symm.trans head)
  obtain ⟨_,_,prior,before,sel⟩ := atTopCaller inv.toInvariant src head
  have vis := Control.activeContext sel.1 sel.2
  have archive := sourceFrameArchive src
  rcases List.mem_cons.mp which with heartbeat | others
  · have buf := heartbeatLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [heartbeat]; decide)
    change f.edge.before.regValue .r14 = f.edge.before.regValue .rsp + 7 at buf
    obtain ⟨pre,v,atRead,earlier,history,readSel,aligned,stack⟩ :=
      (privconst% ProvableZdr.Gate.Census.Prov.CleanupFrames ProvableZdr.Gate.Proof.Census.Prov.beforeCaller)
        inv.toInvariant src.extra.transfers archive head
    obtain ⟨g,tail,shape,outer⟩ := heartbeatCaller_of_rows checkedRootRows checkedRootContinuations
      atRead earlier history readSel heartbeat
    have outerHead : (callStack pre).head? = some g := by rw [shape]; rfl
    obtain ⟨b,rest,gs,bs,_⟩ := mainCallerFrames atRead earlier history outerHead (by rw [outer]; decide)
    change AlignedAtSpec (FrameTable.frameOf f.edge.before.RIP.toNat) _ _ at aligned
    have spec : FrameTable.frameOf f.edge.before.RIP.toNat = .rel 0xffffffffffffffe8 .shared := by rw [heartbeat]; decide +kernel
    rw [spec] at aligned
    obtain ⟨g',_,other,sp,_,_,_,_⟩ := aligned
    obtain ⟨rfl,_⟩ := List.cons.inj (other.symm.trans shape)
    change f.edge.before.regValue .rsp = _ at sp
    rw [gs] at sp
    rw [heartbeat] at ptr len
    change _ = f.edge.before.regValue .r14 at ptr
    change _ = 1 at len
    rw [ptr,len,buf,sp]
    exact span_of_bounds (by decide) (by decide)
  rcases List.mem_cons.mp others with eof | phase
  · have buf := markerEofLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [eof]; decide)
    change f.edge.before.regValue .rbx = f.edge.before.regValue .rsp + 8 at buf
    obtain ⟨g,stack,fs,gs,sp⟩ :=
      mainCallerFrames
        inv.toInvariant src.extra.transfers archive head (by rw [eof]; decide)
    rw [eof] at ptr len
    change _ = f.edge.before.regValue .rbx at ptr
    change _ = 1 at len
    rw [ptr,len,buf,sp]
    exact span_of_bounds (by decide) (by decide)
  · have sites : ∀ n ∈ [0x4038d7,0x403954], 0x4011b1 ≤ n ∧ n ≤ 0x4057e4 ∧
        FrameTable.frameOf n = .rel 0xfffffffffffff9d8 .phase ∧ readBufferReg n = .r13 := by decide +kernel
    obtain ⟨lo,hi,frame,reg⟩ := sites _ phase
    have fixed : f.edge.before.regValue .rsp = BitVec.ofNat 64 Control.phaseSP :=
      BitVec.toNat_inj.mp (prior.endpoint.refined.machine.dispatcher.stack _ vis (.inl ⟨lo,hi⟩))
    have bounds : f.edge.before.regValue .r13 = f.edge.before.regValue .rsp + 0x1e0 ∧
        (Engine.syscallArguments (ThreadContext.capture s)).arg3.toNat ≤ 1024 := by
      rcases List.mem_cons.mp phase with status | discard
      · exact ⟨statusLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [status]; decide),
          by rw [len,status]; change 1 ≤ 1024; decide⟩
      · have here := List.mem_singleton.mp discard
        exact ⟨discardLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [here]; decide),
          by rw [len,here]; change 1024 ≤ 1024; decide⟩
    rw [ptr,reg,bounds.1,fixed]
    apply span_of_bounds (by decide)
    have len := bounds.2
    change 0x447bb0 + _ ≤ _
    omega

theorem marker_span {h s w} (inv : InvSrc h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat = 0x4009e9) : IssueSpan s := by
  unfold IssueSpan
  dsimp only
  obtain ⟨f,head,_,ptr,len⟩ := readArguments_at_issue inv.toInvariant src.extra.transfers src.prefixMachine on pc
  obtain ⟨g,other,which⟩ := caller
  cases Option.some.inj (other.symm.trans head)
  obtain ⟨_,_,prior,before,sel⟩ := atTopCaller inv.toInvariant src head
  obtain ⟨limit,endOfBuffer⟩ := markerReadExtent prior before (Control.activeContext sel.1 sel.2) which
  obtain ⟨g,stack,fs,gs,sp⟩ := mainCallerFrames inv.toInvariant src.extra.transfers (sourceFrameArchive src) head (by rw [which]; decide)
  rw [which] at ptr len
  change _ = f.edge.before.regValue .r15 at ptr
  change _ = f.edge.before.regValue .rbx at len
  change (f.edge.before.regValue .rbx).toNat ≤ 16 at limit
  change f.edge.before.regValue .r15 + f.edge.before.regValue .rbx = f.edge.before.regValue .rsp + 32 at endOfBuffer
  rw [sp] at endOfBuffer
  have shifted := congrArg (fun word => word - f.edge.before.regValue .rbx) endOfBuffer
  simp only [BitVec.add_sub_cancel] at shifted
  have p := congrArg BitVec.toNat shifted
  change (f.edge.before.regValue .r15).toNat = ((0x44bfc0 : BitVec 64) - f.edge.before.regValue .rbx).toNat at p
  rw [BitVec.toNat_sub_of_le (by change (f.edge.before.regValue .rbx).toNat ≤ 0x44bfc0; omega)] at p
  change _ = 0x44bfc0 - _ at p
  rw [ptr,len]
  apply span_of_bounds <;> omega

/-- All eight direct callers use buffers wholly inside the gate's writable segment.
The output caller can select a prefix of the reply record or the discard array. -/
theorem read_span_at_issue (spill : OutputSpill) {h s w} (inv : InvSrc h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4000ce) : IssueSpan s := by
  obtain ⟨f,head,calls,ptr,len⟩ := readArguments_at_issue inv.toInvariant src.extra.transfers src.prefixMachine on pc
  have callers : ∀ n ∈ gateDirectSources 0x4000c0,
      n ∈ [ReleasePC.headerRead,ReleasePC.bodyRead] ∨ n ∈ [0x4005ab,0x400a4b,0x4038d7,0x403954] ∨
      n = 0x4009e9 ∨ n = 0x405781 := by decide +kernel
  rcases callers _ calls with wire | fixed | marker | output
  · exact wire_span inv src on pc ⟨f,head,wire⟩
  · exact fixed_span inv src on pc ⟨f,head,fixed⟩
  · exact marker_span inv src on pc ⟨f,head,marker⟩
  · obtain ⟨_,_,prior,before,sel⟩ := atTopCaller inv.toInvariant src head
    have limits := outputReadExtent_of_spill spill prior before (Control.activeContext sel.1 sel.2) output
    rw [output] at ptr len
    change _ = f.edge.before.regValue .rbp at ptr
    change _ = f.edge.before.regValue .r13 at len
    unfold IssueSpan
    dsimp only
    rw [ptr,len]
    change OutputExtent (f.edge.before.regValue .rbp) (f.edge.before.regValue .r13) at limits
    rcases limits with ⟨p,n⟩ | ⟨lo,hi⟩
    · rw [p,n]; exact span_of_bounds (by decide) (by decide)
    · apply span_of_bounds <;> omega

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Src
end

/-! ## From `ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRows` -/
section
namespace ProvableZdr.Gate.Proof.Pid1Entries.Phase.Src
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Census.Prov WriteCensus Sub.Kept
set_option maxRecDepth 65536
abbrev ctxOf (s : KernelState) : ThreadContext := ThreadContext.capture s

theorem here_of {s : KernelState} (sel : Control.selected s) : Here s (ctxOf s) :=
  Or.inl (Control.activeContext sel.1 sel.2)

end ProvableZdr.Gate.Proof.Pid1Entries.Phase.Src
end

/-! ## From `ProvableZdr.Gate.Proof.Sub.SealSite.AcceptedRead` -/
section
namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch
/-- The saved read under a marked or unmarked attempt uses a pipe. -/
def ReadPipeAt (marked : Bool) : Prop :=
  ∀ {h s w task entry i q}, InvSrc h s w → SavedCall h s task entry 0 →
    Active h i q → q.marker.isSome = marked →
    ∃ file id, savedFile s task entry = some file ∧ file.target = .pipe id

theorem ReadPipeAt.file {marked h w} {e : Edge} {c i q} (supply : ReadPipeAt marked)
    (inv : InvSrc h e.before w) (site : siteAt h e.before = .launch)
    (cs : CallStep h e c i q) (nr : c.nr = 0) (kind : q.marker.isSome = marked) :
    ∃ file id, e.callFile c = some file ∧ file.target = .pipe id := by
  obtain ⟨task,entry,saved,_,file⟩ := HandlerWalks.saved_of_call site cs.call cs.tid
  rw [nr] at saved
  obtain ⟨f,id,lookup,target⟩ := supply inv saved cs.active kind
  exact ⟨f,id,file.trans lookup,target⟩

set_option quotPrecheck false in
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
/-- A nonnegative pipe read accepted by the monitor is a marker, an output chunk, or EOF.
The monitor checks the actual pipe against the attempt before accepting any of the three. -/
theorem readRow_of_valid {h e c i q n f id}
    (valid : (monAt installed (h ++ [e])).valid = true) (silent : Silent h e c i q)
    (nr : c.nr = 0) (result : c.result = some n) (nonneg : 0 ≤ n)
    (file : e.callFile c = some f) (target : f.target = .pipe id) :
    ∃ update, ReadRow e c (monAt installed h) q n update := by
  have checks : Checks (monAt installed h) e c q := by
    refine ⟨by simp [nr, launchNumbers], fun _ f' found => ⟨id, ?_⟩, by simp [nr], by simp [nr],
      by simp [nr]⟩
    cases Option.some.inj (file.symm.trans found)
    exact target
  rw [monAt_request silent checks result] at valid
  change (RequestStep (monAt installed h) q e c n).valid = true at valid
  rw [privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep.eq_def] at valid
  have notIntr : (n == -4) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp [nr, file, target, notIntr, Int.not_lt.mpr nonneg] at valid
  cases waited : q.waited with
  | none => simp [waited] at valid
  | some status =>
    by_cases zero : c.args.arg3 = 0
    · simp [waited, zero] at valid
    cases returned : returnedBytes e c c.args.arg2 with
    | none => simp [waited, returned] at valid
    | some bytes =>
      have read : SinkRead e c q n id bytes :=
        ⟨⟨f,file,target⟩,nonneg,by simp [waited],zero,returned⟩
      have nonzero : ¬ c.args.arg3 = 0#64 := zero
      simp [waited, nonzero, returned] at valid
      split at valid
      · rename_i marker
        exact ⟨_,.marker read marker.1.1 marker.1.2 marker.2⟩
      split at valid
      · contradiction
      rename_i both
      have pipe : q.pipes[1]? = some id :=
        Classical.byContradiction (fun no => both (.inl no))
      have drained : q.drained = false := Bool.eq_false_iff.mpr (fun yes => both (.inr yes))
      cases marked : q.marker with
      | none => simp [marked] at valid
      | some m =>
        simp only [marked] at valid
        by_cases pos : 0 < n
        · exact ⟨_,.output read pipe drained marked pos⟩
        simp only [ite_eq_right pos] at valid
        cases kill : q.kill with
        | none => simp [kill] at valid
        | some k =>
          simp only [kill] at valid
          split at valid
          · contradiction
          rename_i ok
          exact ⟨_,.eof read pipe drained marked (by omega) kill (by omega)⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
end

/-! ## From `ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseMachine` -/
section
namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov
namespace Sub.SealSite.Src
open Sub.Kept
/-- The engine's parts at every reachable state (main proof: `Sub.Kept.parts_of_inv`). -/
def PartsOfInv : Prop := ∀ {h s w}, InvSrc h s w → Parts h s

theorem PartsOfInv.past (parts : PartsOfInv) {h s w} (inv : InvSrc h s w) :
    ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := by
  intro pre x tail split
  obtain ⟨c, inv'⟩ := inv_split inv.toInvariant split
  exact parts (InvSrc.mk inv' (by src_at))

/-- An edge whose source shows PID 1 makes no PID-1 call. -/
theorem no_call_of_shown {y : Edge} {ctx : ThreadContext} (shown : Control.scrubContext y.before = some ctx)
    {c : Call} (call : y.call = some c) : c.tid ≠ pid1 := by
  intro pid
  obtain ⟨task, entry, found, carries, _⟩ := Pid1Entries.carried_of_call call pid
  exact not_carries_of_shown shown found carries

/-- A step from a state hiding PID 1's context to one showing it completes PID 1's saved call,
whose return point is the shown PC. (a copy of `Sub.Kept`'s private `hidden_install`.) -/
theorem hidden_install {h w} {e : Edge} {target : BitVec 64}
    (inv : InvSrc h e.before w) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (hidden : Control.scrubContext e.before = none) (shown : parentAt e.after target) :
    ∃ task entry, e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
      entry.returnPoint.rip = target := by
  obtain ⟨ctx, shownCtx, rip⟩ := shown
  have idle : ¬ Control.selected e.before := fun selected => by
    have live := Control.activeContext selected.1 selected.2
    rw [hidden] at live
    cases live
  have unparked : ∀ task saved, e.before.external.task? pid1 = some task →
      task.phase ≠ .parked saved := by
    intro task saved found phase
    simp [Control.scrubContext, found, phase, bind, Option.bind, pure] at hidden
  have measured : ∀ {held : ThreadContext}, Coverage.Source e.before held →
      ∃ task entry, e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
        held.RIP = entry.returnPoint.rip := by
    rintro held (⟨selected, _⟩ | ⟨task, found, phase⟩ | ⟨task, entry, v, found, carries, rfl⟩)
    · exact (idle selected).elim
    · exact (unparked task held found phase).elim
    · exact ⟨task, entry, found, carries, rfl⟩
  have frame := peerContextFrame inv.toInvariant mi step (fun _ _ => idle)
  cases lookup : e.after.external.task? pid1 with
  | none => simp [Control.scrubContext, lookup] at shownCtx
  | some task =>
    cases phase : task.phase with
    | user =>
      by_cases current : e.after.external.current = some pid1
      · have user : (e.after.external.task? pid1).any (fun t => t.phase.isUser) = true := by
          simp [lookup, phase, Task.Phase.isUser]
        have live := Control.activeContext (s := e.after) current user
        obtain rfl : ThreadContext.capture e.after = ctx := Option.some.inj (live.symm.trans shownCtx)
        obtain ⟨held, source, rip', _⟩ := frame.live ⟨current, user⟩
        obtain ⟨t, en, found, carries, r⟩ := measured source
        exact ⟨t, en, found, carries, r.symm.trans (rip'.symm.trans rip)⟩
      · simp [Control.scrubContext, lookup, phase, current, guard, bind, Option.bind] at shownCtx
    | parked saved =>
      have eq : saved = ctx := by
        simpa [Control.scrubContext, lookup, phase, bind, Option.bind, pure] using shownCtx
      subst eq
      obtain ⟨prev, was, kept | ⟨selected, _⟩⟩ := frame.task task lookup
      · rw [phase] at kept
        rcases kept with same | ⟨entry, v, carries, rfl⟩
        · exact (unparked prev _ was same).elim
        · exact ⟨prev, entry, was, carries, rip⟩
      · exact (idle selected).elim
    | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
      simp [Control.scrubContext, lookup, phase, bind, Option.bind] at shownCtx

end Sub.SealSite.Src
end ProvableZdr.Gate.Proof
end

/-! ## From `ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseSteps` -/
section
namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup Census Census.Prov
namespace Sub.SealSite.Src
open Sub.Kept
/-- No selected instruction shows PID 1 at a gate PC omitted by the ordinary and crypto
successor tables. A syscall instruction hides the issuing context until completion. -/
theorem own_not_at (parts : PartsOfInv) {target : BitVec 64}
    (lo : 0x400000 ≤ target.toNat) (hi : target.toNat < 0x407000)
    (flows : successors.all (avoids target.toNat) = true)
    (crypto : ReleasePC.cryptoCalls.all (fun r => r.2.2 != target.toNat) = true)
    {h s w i u es} (inv : InvSrc h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    ¬ parentAt u target := by
  rintro ⟨ctx, shown, rip⟩
  have pts := parts inv
  rcases inv.endpoint.refined.machine.control active with gate | live
  · have reached := Census.gate_reached_of_gateInstruction gate
    obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
    have spec := specFn inv.toInvariant active rfl step
    cases kind with
    | sys =>
      obtain ⟨task, entry, found, phase, _⟩ := spec
      simp [Control.scrubContext, found, phase, bind, Option.bind] at shown
    | ord se np =>
      obtain ⟨row, holds, next⟩ := spec
      have selU : Control.selected u :=
        ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
      have uR : u.RIP.toNat = target.toNat := by
        rw [Control.activeContext selU.1 selU.2] at shown
        cases Option.some.inj shown
        rw [show u.RIP = (ThreadContext.capture u).RIP from rfl, rip]
      have avoid := List.all_eq_true.mp flows
      cases se with
      | retPop =>
        obtain ⟨_, f, tail, cs, _, urip⟩ := ret_target inv.toInvariant pts active mem holds next
        have frow := selected_top_frame_flow inv.toInvariant pts (parts.past inv) active reached cs
        have member : f ∈ callStack h := cs ▸ List.mem_cons_self
        obtain ⟨_, _, _, contEq⟩ := frame_fn inv.toInvariant member
        have a := avoid _ frow
        simp only [avoids, Bool.and_eq_true, bne_iff_ne, ne_eq] at a
        rw [urip, contEq] at uR
        exact a.2 uR
      | callPush n =>
        obtain ⟨t, shape, _, _⟩ := call_row mem
        have urip : u.RIP = t := by
          rcases shape with rfl | rfl
          · exact next.1
          · exact next.1
        have flow : flowOf s.RIP.toNat (.ord (.callPush n) np) = .call t.toNat (s.RIP.toNat + n) := by
          rcases shape with rfl | rfl <;> rfl
        have a := avoid _ (flow ▸ row_mem mem)
        simp only [avoids, Bool.and_eq_true, bne_iff_ne, ne_eq] at a
        rw [urip] at uR
        exact a.1 uR
      | retireConst v =>
        have ok : (s.RIP.toNat == 0x400083 && nextFn s.RIP.toNat np) = true := rowFn_of_mem mem
        simp only [Bool.and_eq_true] at ok
        obtain ⟨ts, flow, uIn⟩ := next_step (se := .retireConst v) pts.stack.toSS active next ok.2
        have a := avoid _ (flow ▸ row_mem mem)
        simp only [avoids, Bool.not_eq_true'] at a
        rw [uR] at uIn
        exact absurd uIn (by simpa using a)
      | keep | add _ | setConst _ | fromR12 =>
        obtain ⟨ts, flow, uIn⟩ := next_step pts.stack.toSS active next (rowFn_of_mem mem)
        have a := avoid _ (flow ▸ row_mem mem)
        simp only [avoids, Bool.not_eq_true'] at a
        rw [uR] at uIn
        exact absurd uIn (by simpa using a)
  · rcases live_gate_arrival live step ⟨ctx, shown, rip⟩ lo hi with
      ⟨quiet, _⟩ | ⟨_, _, _, _, _, call⟩
    · simp [parentInstruction, active.1, active.2] at quiet
    · have c := List.all_eq_true.mp crypto _ call.call
      exact (bne_iff_ne.mp c) rfl

end Sub.SealSite.Src
end ProvableZdr.Gate.Proof
end

/-! ## From `ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseRetry` -/
section
namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov
open X86.Syntax (Reg)
namespace Sub.SealSite.Src
open Sub.Kept Pid1Entries.Phase ProvableZdr.Gate.Proof.Pid1Entries.Phase.Src
theorem callStack_keep {pre : List Edge} :
    ∀ (L : List Edge), (∀ x ∈ L, parentInstruction x = none) → callStack (pre ++ L) = callStack pre
  | [], _ => by simp
  | x :: L, hL => by
    have rest := callStack_keep (pre := pre ++ [x]) L (fun y m => hL y (List.mem_cons_of_mem _ m))
    rw [show pre ++ x :: L = (pre ++ [x]) ++ L by simp, rest, callStack_snoc,
      Coverage.stackChange_of_peer (hL x List.mem_cons_self)]
    rfl

end Sub.SealSite.Src
end ProvableZdr.Gate.Proof
end

/-! ## From `ProvableZdr.Gate.Proof.Sub.SealSite.FrameRecord` -/
section
namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census Census.Prov
namespace Sub.SealSite.Src
open Sub.Kept Pid1Entries.Phase ProvableZdr.Gate.Proof.Pid1Entries.Phase.Src
/-- The stored bytes of a byte-swapped 32-bit length are its big-endian encoding. -/
theorem be4_encoding (n : Nat) :
    (List.range 4).map (storedByte (bswapSpec (BitVec.ofNat 32 n))) = (Hpke.be 4 n).data.toList := by
  simp only [Standards.SECG.ECC.Encoding.natToOctets, Array.toList_map, Array.toList_range]
  apply List.map_congr_left
  intro i mem
  have hi : i < 4 := List.mem_range.mp mem
  rw [X86Proofs.storedByte_bswapSpec _ hi]
  apply UInt8.toNat_inj.mp
  simp [storedByte, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul, UInt8.toNat_ofNat',
    show 2 ^ 8 = 256 by decide]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> (simp only [Nat.reducePow, Nat.reduceSub]; omega)

end Sub.SealSite.Src
end ProvableZdr.Gate.Proof
end
