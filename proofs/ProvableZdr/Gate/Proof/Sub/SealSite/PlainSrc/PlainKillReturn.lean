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
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainKillPending
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainSite
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Shim

/-! Mirror of `ProvableZdr.Gate.Proof.Sub.SealSite.PlainKillReturn` on `InvSrc` (generated by `gen.py`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open ProvableZdr.Gate.Proof.Sub.SealSite.Src
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs Sub.Kept
open Pid1OpenSites.Launch
/-- A completed carried call restores the proper wrapper continuation and updates the
monitor using the same return value. The marker case keeps the bytes the monitor observed. -/
theorem killW_return_of_readPipe (source : ReachedSource) (post : PostForkSilent) (waitSite : WaitSite)
    (markerPipe : ReadPipeAt false)
    {h s w d u es w' task entry st mb j val c} (inv : InvSrc h s w)
    (next : InvSrc (h ++ [⟨s, d, u, es⟩]) u w') (step : Engine.step P s d = .next u es)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (site : siteAt h s = .launch ∧ ¬ Prepare h s) (kind : KCall st entry j)
    (mem : KMem st s j) (mon : KMon st mb h j)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (result : c.result = some val.toInt) :
    KState (h ++ [⟨s, d, u, es⟩]) u (entry.complete val) := by
  obtain ⟨nr, args, _⟩ := call_entry call pid found carries
  have silent := fun {t q} (act : Active h t q) =>
    post inv site step call pid act
  have rax := complete_rax entry val
  have r13 : (entry.complete val).get .r13 = entry.context.get .r13 := complete_regs _ _ _ (by decide)
  cases kind with
  | kill ret num =>
    obtain ⟨keys, a, r, t, q, coll, unwaited⟩ := mon
    have kept := killW_killed inv site.1 coll (silent coll.active) (nr.trans num) result
    refine ⟨st, mb, .k0, .killWrap ?_, trivial, keys, a, r, t, _, kept, unwaited⟩
    change entry.returnPoint.rip.toNat ∈ _; rw [ret]; decide
  | wait ret num slot child =>
    obtain ⟨keys, a, r, t, q, coll, unwaited⟩ := mon
    have atRet : (entry.complete val).RIP.toNat ∈ [0x400272, 0x40389a] := by
      change entry.returnPoint.rip.toNat ∈ _; rw [ret]; decide
    by_cases matched : val = entry.context.get .r13
    · have who : val = c.args.arg1 := args ▸ matched.trans child.symm
      obtain ⟨status, word, waited⟩ := killW_wait_return waitSite inv next site.1 coll unwaited
        (silent coll.active) (nr.trans num) (who ▸ result) (by rw [args, slot]; rfl)
      exact ⟨status, .empty, .w1, .waited atRet (rax.trans (matched.trans r13.symm)), word, waited⟩
    · exact ⟨st, mb, .off, .waitBad atRet (by rwa [rax, r13]), trivial, trivial⟩
  | marker ret num slot one status ptr =>
    obtain ⟨keys, a, r, t, q, coll, waited, unmarked, empty⟩ := mon
    have nr0 := nr.trans num
    have si := silent coll.active
    have atRet : (entry.complete val).RIP.toNat ∈ [0x4000d0, 0x4038dc] := by
      change entry.returnPoint.rip.toNat ∈ _; rw [ret]; decide
    have ebp : ((entry.complete val).get .rbp).setWidth 32 = st := by
      rw [complete_regs _ _ _ (by decide)]; exact status
    have saved := marker_spill_kept source inv step found carries num slot one mem
    obtain ⟨_,_,file,target⟩ := markerPipe.file inv site.1 si.step nr0 (by simp [unmarked])
    by_cases intr : val = eintr
    · have unchanged := coll.kept (read_interrupted_outcome si nr0 result file target (by rw [intr]; decide))
      exact ⟨st, mb, .w3, .intr atRet ebp (r13.trans ptr) (rax.trans intr), saved,
        keys, a, r, t, q, unchanged, waited, unmarked, empty⟩
    cases sign : val.msb with
    | true => exact ⟨st, mb, .off, .failed atRet (by rwa [rax]) (by rwa [rax]), trivial, trivial⟩
    | false =>
      have nonneg := BitVec.toInt_nonneg_of_msb_false sign
      obtain ⟨_,row⟩ := readRow_of_valid next.endpoint.monitor si nr0 result nonneg file target
      cases row with
      | @marker _ bytes observed index _ small =>
        have memoryRead : memory u pid1 c.args.arg2.toNat val.toInt.toNat = some bytes := by
          simpa [returnedBytes, result, pid, nonneg, guard, bind, Option.bind, pure] using observed.bytes
        have n : val.toNat = bytes.size := by rw [(memory_bytes memoryRead).1, BitVec.toNat_toInt_of_msb _ sign]
        exact ⟨st, bytes, .m4, .marked atRet ebp (by rw [rax]; exact n) small, saved,
          killW_marker coll waited unmarked empty si nr0 result observed index small⟩
      | output _ _ _ mark _ => simp [unmarked] at mark
      | eof _ _ _ mark _ _ _ => simp [unmarked] at mark

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
