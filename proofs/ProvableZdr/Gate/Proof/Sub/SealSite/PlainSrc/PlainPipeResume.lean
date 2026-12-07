import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainPipeStall
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainPipePark
import ProvableZdr.Gate.Census.FastSite
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Contracts.Cleanup.ReleaseTurn
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.Contracts.Coverage.KernelWalk
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Receive.WrapperReplyKernel
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.Sink.ResumeEdge
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.Contracts.Wire.ReadReply
import ProvableZdr.Gate.Contracts.Wire.ReadWaitChildFrame
import ProvableZdr.Gate.Contracts.Wire.WrapperReturn
import ProvableZdr.Gate.Contracts.Wire.WritePendingDelay
import ProvableZdr.Gate.Contracts.Wire.WriteReplySelection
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
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry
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
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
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
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.KfFields.CallsReplyHistory
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntrySource
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PeerKernel
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeCopy
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeRetry
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Resume
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WrapperStorage
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkPointwise
import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSignals
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriterCatalog
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Source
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
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadFrameLayout
import ProvableZdr.Gate.Proof.WriteHistory
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Ext
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Shim

/-! Mirror of `ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipeResume` on `InvSrc` (generated by `gen.py`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open ProvableZdr.Gate.Proof.Sub.SealSite.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts Extra.KernelStop
open Receive HandlerWalks ProvableZdr.Gate.Proof.Receive ProvableZdr.Gate.Proof.Sub.HandlerWalks ProvableZdr.Gate.Proof.Sub.HandlerWalks.Src
/-- A resumed read uses the buffer of the parked scalar call. Activation, recording
the result, restoring the previous selection and the driver sweep all preserve its
copy and queue update. The observable count may exceed the saved iterator length. -/
theorem pipeReport_resume (source : ReachedSource) {h s w u es a task en file addr len total f id}
    (inv : InvSrc h s w)
    (step : Engine.step P s (.resume pid1 a) = .next u es) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked en (.pipeRead file addr len))
    (atFile : s.external.openFiles.openFiles.get? file = some f) (target : f.target = .pipe id)
    (cap : len ≤ total) (span : ReadSpan addr.toNat total) :
    PipeReadEffect s.external u.external id addr.toNat total ((Attempt.callValue u pid1).map BitVec.toInt) ∧
      ReadStallFrame s.external u.external ((Attempt.callValue u pid1).map BitVec.toInt) := by
  have src := source inv
  let base : Context := ⟨s.external,a,[],none,Engine.cpuInfo P⟩
  let ctx := {base with failedGrowths := some []}
  let k := pipeCaller s.external task en
  let active := {ctx with kernel := k}
  let caller := {task with phase := Task.Phase.syscall en}
  let bs : List UserBuffer := [⟨addr.toNat,len⟩]
  have kind : PipeReadWait file (.pipeRead file addr len) bs len := .scalar addr len
  have off := pid1_resume_off_cpu found phase step
  have quiet := inv.endpoint.pid1Quiet.not_pending found
  have normal : a.head? ≠ some .interrupt := by
    intro head
    obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp head
    have rejected := quiet_interruptible_resume_reject rest found phase off quiet (by rfl)
    rw [rejected] at step; contradiction
  obtain ⟨opened,pipeId,q,sp,openedAt,tag,live,blocking,current,space,home,pages,_,_⟩ :=
    pipe_read_inputs inv.toInvariant src.machine src.extra.stop found phase kind KernelFrame.Grows.refl
  cases Option.some.inj (atFile.symm.trans openedAt)
  cases OpenTarget.pipe.inj (target.symm.trans tag)
  have row : k.task? pid1 = some caller := by simp [k,caller,pipeCaller,task?_setTask]
  have ready : BssSpaceReady k := BssSpaceReady.of_resumeKernel inv.toInvariant rfl rfl home
  have short := span.prefix cap
  have storage := resuming_pipe_storage (c := active) ready row (by rfl : caller.phase = .syscall en)
    file f id openedAt tag addr.toNat len short
  have files : PipeFiles file k := by
    refine ⟨⟨f,id,openedAt,tag⟩,?_,⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩⟩
    intro key f atF ep shape
    have ok := src.extra.stop.files key f atF
    rw [shape] at ok; exact ok
  have bound : len ≤ Files.maxRwCount := by
    simpa only [Nat.zero_add] using (src.extra.stop.blocked _ _ _ _ found phase (.inl rfl)).1.1
  have small : len < 2^63 := Nat.lt_of_le_of_lt bound (by decide)
  obtain ⟨r,raw,rfl⟩ := Resume.resume_cases step
  obtain ⟨v,final,wrapped,kernel⟩ := Resume.run_value raw
  change (growingStacks (withDriverReleaseOnCompletion pid1 (resumeStep pid1))).run base = .ok (v,final) at wrapped
  cases actual : (Pipe.resumeRead file bs len).run active with
  | error why =>
    have stopped := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeReadGrowth ProvableZdr.Gate.Proof.Extra.KernelStop.forward_error)
      found phase off normal kind actual
    have noGrowth : ∀ id st n rem, why ≠ .input (.grewStack id st n rem) := by
      rintro id st n rem rfl; exact storage.no_growth actual
    rw [VM.growingStacks_run_error _ base why stopped noGrowth] at wrapped; contradiction
  | ok pair =>
    obtain ⟨out,mid⟩ := pair
    have done_ := pipe_read_done (c := active) pages (by simp [active,ctx]) files openedAt tag live blocking
      rfl current space home rfl bound actual
    have tables := pipeRetry_tables openedAt tag live addr.toNat len short.1 actual
    obtain ⟨last,native,clean,pipe,bytes,observed⟩ := pipeRetry_park (ctx := ctx) found phase off quiet normal
      (fun z same => pipeRetry_held source inv found phase (same.trans tables)) actual done_
    have swept := resume_sweep_ok found native clean
    rw [VM.growingStacks_run_ok _ base last 0 swept] at wrapped
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj wrapped)
    have effect : PipeReadEffect k mid.kernel id addr.toNat total (readResult out) := by
      cases empty : q.isEmpty with
      | false => exact (nonemptyCopy_retry openedAt tag live empty _ _ short.1 actual).effect inv ready rfl live short.2 cap small
      | true => exact (emptyRead_retry openedAt tag rfl live empty _ _ actual).effect live
    have stalled := pipeStall_retry openedAt tag (rfl : k.current = some pid1) live addr.toNat len short.1 small actual
    have queues (p : PipeId) : pipeContent last.kernel p = pipeContent mid.kernel p := by
      simp only [pipeContent,KernelData.pipe?,pipe]
    have after := effect.finish (fun n _ _ => bytes n) (queues id)
    have prior (a : Nat) : gateByteData k a = gateByteData s.external a := by
      simp only [gateByteData,row,found,Option.bind_eq_bind,Option.bind_some]; rfl
    change PipeReadEffect s.external r.kernel id addr.toNat total ((Attempt.callValue {s with external := r.kernel} pid1).map BitVec.toInt)
      ∧ ReadStallFrame s.external r.kernel ((Attempt.callValue {s with external := r.kernel} pid1).map BitVec.toInt)
    rw [kernel,observed]
    refine ⟨?_,?_⟩
    · obtain ⟨copied,used,fit,avail,le,copy,keep,drop,res,pend,eof⟩ := after
      exact ⟨copied,used,fit,avail,le,copy,fun a lo hi => (keep a lo hi).trans (prior a),drop,res,pend,eof⟩
    · intro pending
      obtain ⟨kept,unchanged⟩ := stalled pending
      exact ⟨fun p => (queues p).trans (kept p),fun a => (bytes a).trans ((unchanged a).trans (prior a))⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
