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
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.KfFields.CallsReplyHistory
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntrySource
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostFork
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkPointwise
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriterCatalog
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Observe
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Source
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.NonRun
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RunStack
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.StackSource
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunHistory
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger
import ProvableZdr.Gate.Proof.Sub.Port.HeartbeatWriteSource
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Ext
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainEof
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainReadReturn
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Shim

/-! Mirror of `ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputPhase` on `InvSrc` (generated by `gen.py`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open ProvableZdr.Gate.Proof.Sub.SealSite.Src
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs Sub.Kept
open Pid1OpenSites.Launch

/-- The EOF edge seals the status, marker, and output of this exact collecting attempt. -/
theorem sealedAtOutputEof_of_readPipe (source : ReachedSource) (post : PostForkSilent) (outputPipe : ReadPipeAt true)
    {pre e w0 w1 c keys j r i q marker} (before : InvSrc pre e.before w0)
    (after : InvSrc (pre ++ [e]) e.after w1)
    (step : Engine.step P e.before e.decision = .next e.after e.events) (caller : OutputCaller pre)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) (result : c.result = some 0)
    (coll : Coll pre keys j r i q) (marked : q.marker = some marker) :
    ∃ st f, q.waited = some st ∧ W keys j r f (monAt installed (pre ++ [e])) ∧
      sealRep keys j (frameOf (observedEnding st marker[0]?) q.output) = some f := by
  have machine : Receive.ReachedMachineInv := fun i => (source i).machine
  obtain ⟨ctx, here, row⟩ := Plain.Src.call_site machine before call pid
  have onlyRead : Coverage.syscallRows.all (fun row => row.2 != 0 || row.1 == 0x4000ce) = true := by
    decide +kernel
  have rip : ctx.RIP.toNat = 0x4000ce := by
    have ok := List.all_eq_true.mp onlyRead _ row
    simpa [nr] using ok
  have forkOn : RowHolds ForkOn := fun inv => Row.holds_regs_src ForkOn ForkOn_closed
    (by simp [ForkOn]) rfl (by simp [ForkOn]) inv.toInvariant (source inv)
  have onRow : ∃ p ∈ ForkOn.live, onSpan pre ctx p := by
    rcases caller with a | b
    · exact ⟨sys0 0x403954, by simp [ForkOn], by change 0x4000c0 ≤ ctx.RIP.toNat; omega,
        by change ctx.RIP.toNat ≤ 0x4000d0; omega, a⟩
    · exact ⟨sys0 0x405781, by simp [ForkOn], by change 0x4000c0 ≤ ctx.RIP.toNat; omega,
        by change ctx.RIP.toNat ≤ 0x4000d0; omega, b⟩
  have clear : enterSite e.before = none := by
    apply Pid1Entries.enterSite_none_of_unselected
    obtain ⟨task, entry, found, phase, _⟩ := call_saved call pid
    intro sel
    rcases phase with ph | ⟨wait, ph⟩
    · exact Sub.Pid1Stack.noCarries_of_selected sel found (.inl ph)
    · exact Sub.Pid1Stack.noCarries_of_selected sel found (.inr (.inl ⟨wait, ph⟩))
  have site := site_since forkOn before here onRow clear
  have silent := post before site step call pid coll.active
  obtain ⟨_,_,file,target⟩ := outputPipe.file before site.1 silent.step nr (by simp [marked])
  obtain ⟨_,row⟩ := readRow_of_valid after.endpoint.monitor silent nr result (by decide) file target
  cases row with
  | marker _ _ noMark _ => simp [marked] at noMark
  | output _ _ _ _ pos => omega
  | eof read pipe openPipe _ _ killed code =>
    obtain ⟨st,waited⟩ := Option.isSome_iff_exists.mp read.waited
    exact ⟨st, _, waited, (coll.eof silent nr result read pipe openPipe marked killed code waited).choose_spec⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
