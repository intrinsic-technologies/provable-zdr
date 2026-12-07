import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainPremises
import ProvableZdr.Gate.Census.FastSite
import ProvableZdr.Gate.Census.OnlyStartMain
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Census.Rows.F4011a0P07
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
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P08
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Ext
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Shim

/-! Mirror of `ProvableZdr.Gate.Proof.Sub.SealSite.PlainScratch` on `InvSrc` (generated by `gen.py`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open ProvableZdr.Gate.Proof.Sub.SealSite.Src
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census WriteCensus Sub.Kept Launch CryptoBridge X86Proofs.Lift ProvableZdr.Gate.Proof.Launch
private def scratchRdi : Row where
  anchors := [.at 0x4038f3]
  live := [⟨0x4038fb, 0x40390a, []⟩, ⟨0x4066d0, 0x4066d3, [0x40390a]⟩]
  regs := [.rdi]

private def scratchRdx : Row where
  anchors := [.at 0x4066d3 [0x40390a]]
  live := [⟨0x4066d6, 0x40670f, [0x40390a]⟩]
  regs := [.rdx]

private theorem scratch_rdi (source : ReachedSource) {h s w v} (inv : InvSrc h s w)
    (here : Here s v) (on : ∃ p ∈ scratchRdi.live, onSpan h v p) : v.get .rdi = 0x447bb0 := by
  have holds := Row.holds_regs_src scratchRdi (by decide +kernel) (by simp [scratchRdi])
    rfl (by simp [scratchRdi]) inv.toInvariant (source inv)
  obtain ⟨_, s0, u, i, es, _, ia, sel, ⟨p, mem, lo, hi, _⟩, run, regs⟩ := since_regs rfl inv (holds _ here on)
  cases (List.mem_singleton.mp mem : p = Span.at 0x4038f3)
  have ip : s0.RIP = 0x4038f3 := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
  have eff := (F4011a0P10.row4038f3.step ia.endpoint.refined.machine sel ip run).1
  have ptr : u.regValue .rdi = s0.regValue .rsp + 0x1e0 := eff.writes
  rw [regs _ (by simp [scratchRdi]), ptr, phaseRsp_eq ia.endpoint.refined.machine sel ip (.inl (by decide))]
  rfl

private theorem scratch_rdx (source : ReachedSource) {h s w v} (inv : InvSrc h s w)
    (here : Here s v) (on : ∃ p ∈ scratchRdx.live, onSpan h v p) : v.get .rdx = 0x447bb0 := by
  have holds := Row.holds_regs_src scratchRdx (by decide +kernel) (by simp [scratchRdx])
    rfl (by simp [scratchRdx]) inv.toInvariant (source inv)
  obtain ⟨_, s0, u, i, es, _, ia, sel, ⟨p, mem, lo, hi, chain⟩, run, regs⟩ := since_regs rfl inv (holds _ here on)
  cases (List.mem_singleton.mp mem : p = Span.at 0x4066d3 [0x40390a])
  have ip : s0.RIP = 0x4066d3 := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
  have eff := (F4066d0.row4066d3.step ia.endpoint.refined.machine sel ip run).1
  have ptr : u.regValue .rdx = s0.regValue .rdi := eff.writes
  rw [regs _ (by simp [scratchRdx]), ptr]
  exact scratch_rdi source ia (here_capture sel) ⟨⟨0x4066d0, 0x4066d3, [0x40390a]⟩, by simp [scratchRdi],
    by change 0x4066d0 ≤ s0.RIP.toNat; rw [ip]; decide,
    by change s0.RIP.toNat ≤ 0x4066d3; rw [ip]; decide, chain⟩

private theorem scratch_lower (source : ReachedSource) {h s w} (inv : InvSrc h s w)
    (sel : Control.selected s) (pcs : s.RIP.toNat ∈ [0x406704, 0x406709, 0x40670f])
    (chain : [0x40390a] <+: callSites h) : 0x447bb0 ≤ (s.regValue .rdi).toNat := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pcs
  have stos : (ThreadContext.capture s).RIP.toNat ∈ ReleasePC.stos := by
    change s.RIP.toNat ∈ _; rcases pcs with e | e | e <;> rw [e] <;> decide
  obtain ⟨start, count, byte, prog⟩ := inv.endpoint.refined.machine.scrub.stos _ (Control.activeContext sel.1 sel.2) stos
  have rdx := scratch_rdx source inv (here_capture sel)
    ⟨⟨0x4066d6, 0x40670f, [0x40390a]⟩, by simp [scratchRdx],
      by change 0x4066d6 ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ 0x40670f; omega, chain⟩
  rcases prog.region with ⟨rec, _⟩ | ⟨site, ip, _⟩ | ⟨_, st, _⟩
  · rw [show (ThreadContext.capture s).RIP.toNat = s.RIP.toNat from rfl] at rec
    rcases pcs with e | e | e <;> rw [e] at rec <;> exact absurd rec (by decide)
  · have n := congrArg BitVec.toNat ip
    change s.RIP.toNat = _ at n
    rcases pcs with e | e | e <;> rw [e] at n <;> cases site <;> exact absurd n (by decide)
  · have lower := prog.lower
    rw [st, rdx] at lower
    exact lower

private theorem scratch_store (source : ReachedSource) {pc : BitVec 64} {width : Nat}
    (spec : WriteSpec pc (.rep width)) (small : width ≤ 8) (member : pc.toNat ∈ [0x406704, 0x406709, 0x40670f])
    (caller : Mem2.live.all (fun p => !(decide (p.lo ≤ pc.toNat) && decide (pc.toNat ≤ p.hi)) ||
      p.chain == [0x40390a]) = true) : OwnStepKeeps Mem2 pc.toNat := by
  intro h s w i u es inv _ _ sel atPC on run a q
  have lo := scratch_lower source inv sel (atPC ▸ member) (chain_of_on caller atPC on)
  refine (spec inv.toInvariant sel (BitVec.toNat_inj.mp atPC) run).1 a ?_
  intro may
  obtain ⟨p, mem, min, max⟩ := q
  simp only [Mem2, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases LibStores.rep_addr lo small may with below | above <;>
    rcases mem with rfl | rfl | rfl <;> dsimp at min max <;> omega

/-- The scratch memset leaves the record pointer, status word and marker count below
its destination. -/
theorem mem2_holds (source : ReachedSource) : RowHolds Mem2 := by
  intro h s w inv
  apply Row.holds_src Mem2 Mem2_closed _ _ (by simp [Mem2]) inv.toInvariant (source inv)
  · intro pc mem
    simp only [Mem2, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact scratch_store source SpecialRows.w406704 (by decide) (by decide) (by decide +kernel)
    · exact scratch_store source SpecialRows.w406709 (by decide) (by decide) (by decide +kernel)
    · exact scratch_store source SpecialRows.w40670f (by decide) (by decide) (by decide +kernel)
  · intro p mem
    open Pid1Entries.Phase in
      have rows : Mem2.live.all (fun p => noSys p && noCrypto p) = true := by decide +kernel
    exact CallMisses.ofKept (Pid1Entries.Phase.calls_quiet (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows p mem)).1
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows p mem)).2)

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
