import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainOuterStores
import ProvableZdr.Gate.Proof.Sub.Pid1Table.Pipe2Buffer
import ProvableZdr.Gate.Proof.Pid1Prov.ClockDispatch
import ProvableZdr.Gate.Census.FastSite
import ProvableZdr.Gate.Contracts.Cleanup.ReleaseTurn
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.Proof.FaithfulPrefix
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
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.CatalogFull
import ProvableZdr.Gate.Proof.Sub.ChildEngineCalls.FileReply
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationClosed
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.OtherFileRows
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReplyOtherPermitted
import ProvableZdr.Gate.Proof.Sub.ChildSetup.Step
import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.KfFields.CallsReplyHistory
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntrySource
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkPointwise
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriterCatalog
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Source
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.NonRun
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RunStack
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.StackSource
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunHistory
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger
import ProvableZdr.Gate.Proof.Sub.Port.HeartbeatWriteSource
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Ext
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Shim

/-! Mirror of `ProvableZdr.Gate.Proof.Sub.SealSite.PlainOuterCalls` on `InvSrc` (generated by `gen.py`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open ProvableZdr.Gate.Proof.Sub.SealSite.Src
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Sub.Kept Pid1Entries.Phase ProvableZdr.Gate.Proof.Pid1Entries.Phase.Src
/-- The measured calls on the prepare and cleanup spans. Only clock_gettime and pipe2
copy out a buffer, and the saved operands identify it even when the call is blocked. -/
private def outerNumbers : List Nat := [1, 3, 57, 228, 293]

private def outerSpan (p : Span) : Bool :=
  Coverage.syscallRows.all fun row => !p.has row.1 || outerNumbers.contains row.2

private theorem copy_bounds {r : Row} (bytes : r.bytes = recordBytes) {h s w entry}
    (inv : InvSrc h s w) (held : Contracts.Reply.SavedEntry s entry)
    (row : ((Pid1Prov.savedIssueContext entry).RIP.toNat,
      (Engine.syscallNumber entry.context).toNat) ∈ Coverage.syscallRows)
    (member : (Engine.syscallNumber entry.context).toNat ∈ outerNumbers) :
    Extra.CallWriteBounds r.Q s entry := by
  let nr := Engine.syscallNumber entry.context
  change nr.toNat ∈ outerNumbers at member
  simp only [outerNumbers, List.mem_cons, List.not_mem_nil, or_false] at member
  unfold Extra.CallWriteBounds AvoidRel.SyscallWriteDisjoint
  rcases member with wr | close | fork | clock | pipe
  · rw [show (Engine.syscallNumber entry.context).toNat = 1 from wr]
    trivial
  · rw [show (Engine.syscallNumber entry.context).toNat = 3 from close]
    trivial
  · rw [show (Engine.syscallNumber entry.context).toNat = 57 from fork]
    intro every
    have lo := record_start bytes (every 0)
    omega
  · have site : ∀ row ∈ Coverage.syscallRows, row.2 = 228 → row.1 = 0x400328 := by decide
    have ip : entry.returnPoint.rip - 2 = (0x400328 : BitVec 64) :=
      BitVec.eq_of_toNat_eq (site _ row clock)
    have ret : entry.returnPoint.rip = 0x40032a :=
      (BitVec.sub_add_cancel entry.returnPoint.rip 2).symm.trans (congrArg (fun x : BitVec 64 => x + 2) ip)
    have addr := (Pid1Prov.savedClockArguments inv.toInvariant inv.sourceFacts held ret).2
    rw [show (Engine.syscallNumber entry.context).toNat = 228 from clock]
    intro i lt q
    have lo := record_start bytes q
    rw [addr] at lo
    change 0x5510f1 ≤ 0x447bb0 + i at lo
    omega
  · obtain ⟨which, addr⟩ := Sub.Pid1Table.savedPipe2_buffer inv.toInvariant inv.sourceFacts held
      (BitVec.eq_of_toNat_eq pipe)
    rw [show (Engine.syscallNumber entry.context).toNat = 293 from pipe]
    intro i lt q
    have lo := record_start bytes q
    rw [addr] at lo
    have cap : which.fildes.toNat ≤ 0x451090 := by cases which <;> decide
    omega

private theorem saved_bounds {r : Row} (bytes : r.bytes = recordBytes) {p : Span}
    (safe : outerSpan p = true) {h s w task entry} (inv : InvSrc h s w)
    (parts : Parts h s) (found : s.external.task? pid1 = some task)
    (ph : task.phase = .syscall entry ∨ ∃ wait, task.phase = .blocked entry wait)
    (on : onSpan h (Pid1Prov.savedIssueContext entry) p) : Extra.CallWriteBounds r.Q s entry := by
  have carries : Coverage.Carries task.phase entry := ph.elim Or.inl (fun blocked => .inr (.inl blocked))
  have row := saved_row parts.machine found carries
  have ok := List.all_eq_true.mp safe _ row
  have inside : p.has (Pid1Prov.savedIssueContext entry).RIP.toNat = true := by
    simp only [Span.has, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨on.1, on.2.1⟩
  simp only [inside, Bool.not_true, Bool.false_or, List.contains_iff_mem] at ok
  exact copy_bounds bytes inv ⟨_, found, ph⟩ row ok

private theorem outer_calls {r : Row} (bytes : r.bytes = recordBytes)
    (checked : (r.live.all fun p => outerSpan p && noCrypto p) = true) :
    ∀ p ∈ r.live, CallMisses r p := by
  intro p mem
  have ok := List.all_eq_true.mp checked p mem
  simp only [Bool.and_eq_true] at ok
  refine ⟨?_, ?_, fun _ _ call on => (crypto_off ok.2 call on).elim⟩
  · intro h s w inv parts call on
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    exact saved_bounds bytes ok.1 inv parts found (.inl phase) on
  · intro h s w inv parts task entry wait found phase on
    exact parts.stop.pid1_blocked_write_disjoint found phase
      (saved_bounds bytes ok.1 inv parts found (.inr ⟨wait, phase⟩) on)

set_option maxRecDepth 100000 in
theorem prepare_holds : RowHolds Prep := fun inv =>
  Row.holds Prep (by decide +kernel) prepare_stores (outer_calls rfl (by decide +kernel))
    (by simp [Prep]) inv

set_option maxRecDepth 100000 in
theorem tail_holds : RowHolds F2 := fun inv =>
  Row.holds F2 (by decide +kernel) tail_stores (outer_calls rfl (by decide +kernel))
    (by simp [F2]) inv

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
