import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Plaintext
import ProvableZdr.Gate.Proof.Sub.SealSite.AesFrame
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainOuterCalls
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainPremises
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReplyIndex
import ProvableZdr.Gate.Census.FastSite
import ProvableZdr.Gate.Census.Prov.ConfigStores
import ProvableZdr.Gate.Contracts.Cleanup.History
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
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthSrc
import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.KfFields.CallsReplyHistory
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntrySource
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkPointwise
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriterCatalog
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Facts
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PathA
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PathB
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PrepFailWalk
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.ReplyOffsetRow
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Source
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.NonRun
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RunStack
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.StackSource
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunHistory
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger
import ProvableZdr.Gate.Proof.Sub.Port.HeartbeatWriteSource
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Ext
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Census.Rows.F406060
import ProvableZdr.Gate.Census.Rows.F4062b0
import ProvableZdr.Gate.Census.Rows.F406310
import ProvableZdr.Gate.Census.Rows.F4063b0
import ProvableZdr.Gate.Census.Rows.F406520
import ProvableZdr.Gate.Census.Rows.F406720
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Proof.Pid1Prov.ForkMonitorSource
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.ConfigCalls
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.ConfigWord
import ProvableZdr.Gate.Proof.Sub.Kept.CallsCarrier
import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlotCensusCore
import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlotCore
import ProvableZdr.Gate.Proof.Sub.Kept.R14Rows
import ProvableZdr.Gate.Proof.Sub.Kept.SessionRows
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSlots
import ProvableZdr.Gate.Proof.Sub.Kept.SlotCalls
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WipeCallRow
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoApartSrc
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P08
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Shim

/-! Mirror of `ProvableZdr.Gate.Proof.Sub.SealSite.PlainOuter` on `InvSrc` (generated by `gen.py`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open ProvableZdr.Gate.Proof.Sub.SealSite.Src
open Spec Spec.Gate LinuxUser CallSetup Sub.Kept Pid1Entries.Phase ProvableZdr.Gate.Proof.Pid1Entries.Phase.Src
/-- A waiting reply uses the current cursor index. The exceptional index case is
reserved for a frame whose send has already begun. -/
theorem replyIndex_of_cursor
    (indices : ∀ {h s w}, InvSrc h s w → Pid1Entries.Reply.ReplyIndex installed h w) :
    ReplyIndex := by
  intro h s w keys i r f inv _ _ waiting
  rcases (indices inv).next i (by rw [waiting]; rfl) with eq | ⟨_, _, send, _⟩
  · exact eq.symm
  · rw [waiting] at send
    contradiction

theorem noChildPhase_src : NoChildPhase :=
  fun g => noChildPhaseAt g.toInvariant g.src

set_option maxRecDepth 100000 in
theorem memset1_holds : RowHolds Memset1 := fun inv =>
  Row.holds_regs Memset1 (by decide +kernel) (by simp [Memset1]) rfl (by simp [Memset1]) inv

set_option maxRecDepth 100000 in
theorem cleanup_kill_holds : RowHolds K := fun inv =>
  Row.holds_regs K (by decide +kernel) (by simp [K]) rfl (by simp [K]) inv

theorem header_holds : RowHolds Hdr := fun inv =>
  Row.holds_regs Hdr Hdr_closed (by simp [Hdr]) rfl (by simp [Hdr]) inv

set_option maxRecDepth 100000 in
theorem cleanup_entry_holds : RowHolds F1 := by
  have quiet : F1.live.all (fun p => noSys p && noCrypto p) = true := by decide +kernel
  intro h s w inv
  apply Row.holds F1 (by decide +kernel) (by simp [F1]) _ (by simp [F1]) inv
  intro p mem
  have both := List.all_eq_true.mp quiet p mem
  simp only [Bool.and_eq_true] at both
  exact CallMisses.ofKept (calls_quiet both.1 both.2)

/-- The collected-child join completes the plaintext proof. The prepare, cleanup and seal
rows are discharged at every reached source. -/
theorem replyPlaintext_of_childJoin
    (indices : ∀ {h s w}, InvSrc h s w → Pid1Entries.Reply.ReplyIndex installed h w)
    (join : ChildJoin) : ReplyPlaintext :=
  replySealPlaintext reached_machineInv Coverage.gateTransferCoverage_local (fun inv => inv.sourceFacts)
    memset1_holds prepare_holds cleanup_entry_holds header_holds cleanup_kill_holds tail_holds
    noChildPhase_src (replyIndex_of_cursor indices) join

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
