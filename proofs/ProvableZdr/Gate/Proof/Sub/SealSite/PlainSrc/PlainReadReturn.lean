import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainJoinPhase
import ProvableZdr.Gate.Census.FastSite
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
import ProvableZdr.Gate.Contracts.CallSetup.RetCensus
import ProvableZdr.Gate.Contracts.CallSetup.RetStep
import ProvableZdr.Gate.Contracts.CallSetup.VisibleHistory
import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch
import ProvableZdr.Gate.Contracts.Cleanup.ForkHistory
import ProvableZdr.Gate.Contracts.Cleanup.ReleaseTurn
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.StackOwn
import ProvableZdr.Gate.Contracts.Launch.ForkUserFresh
import ProvableZdr.Gate.Contracts.Launch.SyscallEntry
import ProvableZdr.Gate.Contracts.Receive.LoadBlock
import ProvableZdr.Gate.Contracts.Receive.LoadMonitor
import ProvableZdr.Gate.Contracts.Receive.LoadSym
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.Contracts.Wire.AttestPublicBytes
import ProvableZdr.Gate.Contracts.Wire.ReadWaitChildFrame
import ProvableZdr.Gate.Proof.FaithfulPrefix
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
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteInterrupt
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteStop
import ProvableZdr.Gate.Proof.Machine.Extra.ReceiveStop
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe
import ProvableZdr.Gate.Proof.Machine.Extra.ResumeSafe
import ProvableZdr.Gate.Proof.Machine.Extra.ScheduleSafe
import ProvableZdr.Gate.Proof.Machine.Extra.SendStop
import ProvableZdr.Gate.Proof.Machine.Extra.StartupReplies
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
import ProvableZdr.Gate.Proof.Pid1Prov.KillReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.MemsetReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransferSource
import ProvableZdr.Gate.Proof.Pid1Prov.ReadReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.Wait4Selector
import ProvableZdr.Gate.Proof.QuietCore
import ProvableZdr.Gate.Proof.ReadySealHistory
import ProvableZdr.Gate.Proof.ReceiveChunks
import ProvableZdr.Gate.Proof.RecordedContext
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
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkPointwise
import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSignals
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriterCatalog
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadEdgeCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadPhase
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WipeCallRow
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Source
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.NonRun
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspAt
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RunStack
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.StackSource
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunHistory
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger
import ProvableZdr.Gate.Proof.Sub.Port.HeartbeatWriteSource
import ProvableZdr.Gate.Proof.Sub.SealSite.CallSite
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseMonitor
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseRows
import ProvableZdr.Gate.Proof.Sub.SealSite.SendKept
import ProvableZdr.Gate.Proof.Sub.SealSite.SendRowsClosed
import ProvableZdr.Gate.Proof.Sub.SealSite.SleepResult
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P08
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Ext
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Shim

/-! Mirror of `ProvableZdr.Gate.Proof.Sub.SealSite.PlainReadReturn` on `InvSrc` (generated by `gen.py`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open ProvableZdr.Gate.Proof.Sub.SealSite.Src
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open CallSetup Census Census.Prov Sub.Kept
/-- The two CALLs that read the child's output pipe. -/
def OutputCaller (h : List Edge) : Prop :=
  [0x403954] <+: callSites h ∨ [0x405781] <+: callSites h

/-- The last arrival at the read wrapper's RET records exactly the selected return value.
The caller is the same at completion and every edge after completion leaves PID 1's calls quiet. -/
theorem outputReturn_completion_stack (source : ReachedSource) (returns : CallReturns)
    {h s w} (inv : InvSrc h s w) (sel : Control.selected s)
    (ip : s.RIP = 0x4000d0) :
    ∃ pre e idle w0 w1 c, h = pre ++ e :: idle ∧
      InvSrc pre e.before w0 ∧ InvSrc (pre ++ [e]) e.after w1 ∧
      Engine.step P e.before e.decision = .next e.after e.events ∧ callSites h = callSites pre ∧
      e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0 ∧ c.result = some (s.regValue .rax).toInt ∧
      (∀ x ∈ idle, ∀ c', x.call = some c' → c'.tid ≠ pid1) := by
  have parts : PartsOfInv := fun i => parts_of_source source i
  have cap := Control.activeContext sel.1 sel.2
  have pos : parentAt s 0x4000d0 := ⟨_, cap, ip⟩
  obtain ⟨pre, e, idle, w0, split, before, step, arrived, changed, quiet, _⟩ :=
    last_arrival inv.toInvariant (by decide) pos
  have mi := (parts (InvSrc.mk before (by src_at))).machine
  have peer : parentInstruction e = none := by
    cases who : parentInstruction e with
    | none => rfl
    | some pc =>
      obtain ⟨i, dec, selected, _⟩ := parentInstruction_source who
      rw [dec] at step
      exact (own_not_at (target := 0x4000d0) parts (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (InvSrc.mk before (by src_at)) selected step arrived).elim
  have hidden : Control.scrubContext e.before = none := by
    cases old : Control.scrubContext e.before with
    | none => rfl
    | some ctx =>
      have keep := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed before mi step peer old
      obtain ⟨ctx', shown, rip⟩ := arrived
      rw [keep] at shown
      cases shown
      exact (changed ⟨peer, _, old, rip⟩).elim
  obtain ⟨task, entry, found, carries, ret⟩ := hidden_install (InvSrc.mk before (by src_at)) mi step hidden arrived
  obtain ⟨ctx, shown, _⟩ := arrived
  obtain ⟨c, call, tid⟩ := returns (InvSrc.mk before (by src_at)) step found carries shown
  obtain ⟨nr, _, result⟩ := call_entry (e := e) call tid found carries
  obtain ⟨pc, cont, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
  have issue : pc = 0x4000ce := by
    have eq := congrArg (fun x : BitVec 64 => x - 2) (cont.symm.trans ret)
    change pc + 2 - 2 = (0x4000d0 : BitVec 64) - 2 at eq
    rw [BitVec.add_sub_cancel] at eq
    exact eq.trans (by decide)
  have readRow : Coverage.syscallRows.all (fun row => row.1 != 0x4000ce || row.2 == 0) = true := by
    decide +kernel
  have zero := List.all_eq_true.mp readRow _ regs.row
  rw [issue] at zero
  have peers : ∀ x ∈ idle, Control.scrubContext x.after = Control.scrubContext x.before := by
    intro x member
    obtain ⟨none_, ⟨v, live, _⟩, _⟩ := quiet x member
    obtain ⟨a, b, cut⟩ := List.append_of_mem member
    obtain ⟨_, ix⟩ := inv_split inv.toInvariant (show h = (pre ++ e :: a) ++ x :: b by simp [split, cut])
    have stepX := reached_edge inv.reached x (by rw [split]; simp [member])
    rw [Census.idle_keeps_scrub Receive.pid1VisibleKept_closed ix (parts (InvSrc.mk ix (Sub.Kept.src_prefix (tail := b) inv.src (by simp [split, cut])))).machine stepX none_ live, live]
  have same := Cleanup.reached_observation_across Control.scrubContext (e := e)
    (show Reached installed ((pre ++ [e]) ++ idle) s by simpa [split] using inv.reached) peers
  rw [shown, cap] at same
  rw [callValue_shown shown, ← Option.some.inj same] at result
  have stack : callStack h = callStack pre := by
    rw [split]
    apply callStack_keep
    intro x member
    rcases List.mem_cons.mp member with rfl | m
    · exact peer
    · exact (quiet x m).1
  obtain ⟨_, ⟨w1, after⟩⟩ := inv_around inv split
  refine ⟨pre, e, idle, w0, w1, c, split, (InvSrc.mk before (by src_at)), after, step, ?_, call, tid, ?_, result, ?_⟩
  · simp only [callSites, stack]
  · rw [nr]; simpa using zero
  · intro x mem c' record
    obtain ⟨_, ⟨_, visible, _⟩, _⟩ := quiet x mem
    exact no_call_of_shown visible record

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
