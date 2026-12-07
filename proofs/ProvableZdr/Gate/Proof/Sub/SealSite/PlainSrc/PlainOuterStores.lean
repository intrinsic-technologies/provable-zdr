import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainTail
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainSteps
import ProvableZdr.Gate.Census.FastSite
import ProvableZdr.Gate.Census.OnlyStartMain
import ProvableZdr.Gate.Census.Rows.F400400
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Census.Rows.F4011a0P07
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F4011a0P18
import ProvableZdr.Gate.Census.Rows.F4011a0P19
import ProvableZdr.Gate.Census.Rows.F406060
import ProvableZdr.Gate.Census.Rows.F4062b0
import ProvableZdr.Gate.Census.Rows.F406310
import ProvableZdr.Gate.Census.Rows.F4063b0
import ProvableZdr.Gate.Census.Rows.F406520
import ProvableZdr.Gate.Census.Rows.F4066d0
import ProvableZdr.Gate.Census.Rows.F406720
import ProvableZdr.Gate.Census.Rows.F4067f0
import ProvableZdr.Gate.Contracts.Cleanup.ReleaseTurn
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.Contracts.Coverage.LiveFramesOwn
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.Contracts.Wire.AttestMemcpyControl
import ProvableZdr.Gate.Contracts.Wire.ReadReply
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
import ProvableZdr.Gate.Proof.Machine.ForkHistoryDefs
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkDescriptors
import ProvableZdr.Gate.Proof.Machine.ModelFiles
import ProvableZdr.Gate.Proof.Machine.Pid1Calls
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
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
import ProvableZdr.Gate.Proof.ReadOutcome
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.CatalogFull
import ProvableZdr.Gate.Proof.Sub.ChildEngineCalls.FileReply
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsRetry
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationAt
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationClosed
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.OtherFileRows
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReplyOtherPermitted
import ProvableZdr.Gate.Proof.Sub.ChildSetup.Step
import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlotCensusCore
import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlotCore
import ProvableZdr.Gate.Proof.Sub.Kept.CleanupCore
import ProvableZdr.Gate.Proof.Sub.Kept.CopyWalkSrc
import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.Kept.LibRowsSrc
import ProvableZdr.Gate.Proof.Sub.Kept.LibStoresSrc
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SessionRows
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSlots
import ProvableZdr.Gate.Proof.Sub.Kept.WipeStoreCore
import ProvableZdr.Gate.Proof.Sub.KfFields.CallsReplyHistory
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntrySource
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkPointwise
import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSignals
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Assembly
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriterCatalog
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseWipe
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.TailKeeps
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkRun
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WipeCallRow
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Source
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoApartSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.NonRun
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RunStack
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.StackSource
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunHistory
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger
import ProvableZdr.Gate.Proof.Sub.Port.HeartbeatWriteSource
import ProvableZdr.Gate.Proof.Sub.ReadParts.BlockedSession
import ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadEntryFacts
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadFrameAt
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400400
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P08
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Ext
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P10
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Shim

/-! Mirror of `ProvableZdr.Gate.Proof.Sub.SealSite.PlainOuterStores` on `InvSrc` (generated by `gen.py`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open ProvableZdr.Gate.Proof.Sub.SealSite.Src
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86Proofs CallSetup Census Census.Prov WriteCensus Sub.Kept
/-- All bytes protected in either outer row are at or above the plaintext start. -/
theorem record_start {r : Row} (bytes : r.bytes = recordBytes) {a : Nat}
    (q : r.Q a) : 0x5510f1 ≤ a := by
  obtain ⟨interval, mem, lo, _⟩ := q
  rw [bytes] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact lo

/-- A store through the session base ends before the first plaintext byte. -/
private theorem before_record {r : Row} (bytes : r.bytes = recordBytes) {pc : BitVec 64}
    {disp : BitVec 64} {width : Nat} (spec : WriteSpec pc (.regDisp 3 disp width))
    (bound : 0x44e040 + disp.toNat + width ≤ 0x5510f1)
    (base : ∀ {h s w}, InvSrc h s w → Parts h s → Control.selected s →
      s.RIP.toNat = pc.toNat → s.regValue .rbx = 0x44e040) : OwnStepKeeps r pc.toNat := by
  intro h s w i u es inv parts _ active at_ _ step a q
  have low := record_start bytes q
  have reg : gpr64 s 3 = 0x44e040 := base inv parts active at_
  apply (spec inv.toInvariant active (BitVec.eq_of_toNat_eq at_) step).1 a
  rintro ⟨j, jlt, rfl⟩
  rw [reg, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat] at low
  change 0x5510f1 ≤ ((0x44e040 + disp.toNat) % (2 ^ 64) + j % (2 ^ 64)) % (2 ^ 64) at low
  omega

private theorem session_store {pc disp : BitVec 64} {width : Nat}
    (row : pc.toNat ∈ sessionBlock) (listed : (gateTable pc.toNat).isSome)
    (spec : WriteSpec pc (.regDisp 3 disp width))
    (bound : 0x44e040 + disp.toNat + width ≤ 0x5510f1) : OwnStepKeeps F2 pc.toNat := by
  apply before_record (r := F2) rfl spec bound
  intro h s w inv parts active at_
  apply sessionBase_of_table (ctx := ThreadContext.capture s)
  · change s.RIP.toNat ∈ sessionBlock
    rwa [at_]
  · apply parts.table.1 active
    change (gateTable s.RIP.toNat).isSome
    rwa [at_]

set_option maxRecDepth 65536 in
theorem tail_stores : ∀ pc ∈ F2.byHand, OwnStepKeeps F2 pc := by
  intro pc mem
  simp only [F2, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · intro h s w i u es inv parts past active at_ _ step a q
    exact LibStores.cleanup_400487 inv parts past active at_ step a
      (.inr (by have := record_start (r := F2) rfl q; omega))
  · exact @session_store 0x403a81 _ _ (by decide) (by decide +kernel) W4011a0P10.write403a81 (by decide)
  · exact @session_store 0x403a88 _ _ (by decide) (by decide +kernel) W4011a0P10.write403a88 (by decide)
  · exact @session_store 0x403a99 _ _ (by decide) (by decide +kernel) W4011a0P10.write403a99 (by decide)
  · exact @session_store 0x403aaa _ _ (by decide) (by decide +kernel) W4011a0P10.write403aaa (by decide)

private theorem prepare_fd : OwnStepKeeps Prep 0x4033f6 := by
  apply before_record (r := Prep) rfl W4011a0P08.write4033f6 (by decide)
  intro h s w inv _ active at_
  apply Session.rbx_at _ (Nat.le_refl _) inv _ (Pid1Entries.Phase.Src.here_of active)
  exact ⟨⟨0x4032c7, 0x4033f6, []⟩, by simp [Session.rbxRow, Session.rbxLive],
    by change 0x4032c7 ≤ s.RIP.toNat; exact at_ ▸ (by decide),
    by change s.RIP.toNat ≤ 0x4033f6; exact Nat.le_of_eq at_, List.nil_prefix⟩

/-- Only the stack-scratch caller of memset occurs on the prepare row. -/
private theorem prepare_rep {pc : Nat} (ok : LibStores.repTableOK pc 0x402bfc = true)
    (caller : (Prep.live.all fun p => !(decide (p.lo ≤ pc) && decide (pc ≤ p.hi)) ||
      p.chain == [0x402c62]) = true) : OwnStepKeeps Prep pc := by
  intro h s w i u es inv parts _ active at_ on step a q
  rcases LibStores.table_split ok inv.toInvariant parts active at_ step with stack | top
  · exact stack a (.inr (by have := record_start (r := Prep) rfl q; omega))
  · obtain ⟨xs, eq⟩ := chain_of_on caller at_ on
    obtain ⟨ys, ne⟩ := LibStores.chain_of_top top
    have same := eq.trans ne.symm
    cases same

set_option maxRecDepth 65536 in
theorem prepare_stores : ∀ pc ∈ Prep.byHand, OwnStepKeeps Prep pc := by
  intro pc mem
  simp only [Prep, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact @prepare_fd
  all_goals apply prepare_rep <;> decide +kernel

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
