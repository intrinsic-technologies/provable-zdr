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
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeCopy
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

/-! Mirror of `ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipeEmpty` on `InvSrc` (generated by `gen.py`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open ProvableZdr.Gate.Proof.Sub.SealSite.Src
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Contracts LinuxUserProofs
set_option quotPrecheck false in
local notation "ReadPass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
set_option quotPrecheck false in
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf
/-- EOF and EAGAIN keep the kernel. A blocked reader changes its task phase and
keeps the pipe and all of PID 1's observed memory. -/
def EmptyRead (k u : KernelData) (id : PipeId) (q : LinuxUser.Pipe) (out : Syscalls.Outcome) : Prop :=
  q.buffers = [] ∧ u.pipe? id = some q ∧
    (∀ a, gateByteData u a = gateByteData k a) ∧
    ((out = .returns 0 ∧ k.pipeHasWriter id = false) ∨ out = .returns Errno.EAGAIN.result ∨ out = .blocked)

private theorem ok_bind' {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

theorem emptyRead_pass {ctx final : Context} {out : Syscalls.Outcome} {id : PipeId} {q : LinuxUser.Pipe}
    (current : ctx.kernel.current = some pid1) (found : ctx.kernel.pipe? id = some q)
    (empty : q.isEmpty = true) (file : OpenFileId) (opened : OpenFile) (addr len : Nat) (first : Bool)
    (ran : (ReadPass file opened id [⟨addr,len⟩] len first).run ctx = .ok (out,final)) :
    EmptyRead ctx.kernel final.kernel id q out := by
  have nil : q.buffers = [] := List.isEmpty_iff.mp empty
  change (PipeOf id >>= _).run ctx = _ at ran
  rw [StateT.run_bind,Extra.KernelStop.pipe_lookup_run found,ok_bind'] at ran
  simp only [empty,ite_true,StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases writer : ctx.kernel.pipeHasWriter id with
  | false =>
    simp only [writer,Bool.not_false,ite_true] at ran
    cases ran
    exact ⟨nil,found,fun _ => rfl,.inl ⟨rfl,writer⟩⟩
  | true =>
    simp only [writer,Bool.not_true,Bool.false_eq_true,ite_false] at ran
    split at ran
    · contradiction
    · obtain ⟨blocked,tid,t,en,cur,atTask,_,changed⟩ := Contracts.Attempt.block_run_frame ran
      cases Option.some.inj (cur.symm.trans current)
      refine ⟨nil,changed ▸ found,?_,.inr (.inr blocked)⟩
      intro a
      rw [changed]
      unfold gateByteData
      rw [task?_setTask]
      simp only [ite_true,KernelData.space?,KernelData.setTask,atTask,Option.bind_eq_bind,Option.bind_some]

theorem emptyRead_issue {ctx final : Context} {out : Syscalls.Outcome} {id : PipeId} {q : LinuxUser.Pipe}
    (current : ctx.kernel.current = some pid1) (found : ctx.kernel.pipe? id = some q)
    (empty : q.isEmpty = true) (file : OpenFileId) (opened : OpenFile) (addr count : BitVec 64)
    (positive : min count.toNat maxRwCount ≠ 0)
    (ran : (Syscalls.Pipe.read file opened id addr count).run ctx = .ok (out,final)) :
    EmptyRead ctx.kernel final.kernel id q out := by
  let len := min count.toNat maxRwCount
  change (if len == 0 then pure (Syscalls.Outcome.returns 0) else (PipeOf id >>= _)).run ctx = _ at ran
  simp only [beq_iff_eq,show len ≠ 0 from positive,ite_false,StateT.run_bind,
    Extra.KernelStop.pipe_lookup_run found,ok_bind',StateT.run_get,pure_bind] at ran
  split at ran
  · cases ran
    exact ⟨List.isEmpty_iff.mp empty,found,fun _ => rfl,.inr (.inl rfl)⟩
  · exact emptyRead_pass current found empty file opened addr.toNat len true ran

theorem emptyRead_retry {ctx final : Context} {out : Syscalls.Outcome} {file opened id}
    (atFile : ctx.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    {q : LinuxUser.Pipe} (current : ctx.kernel.current = some pid1)
    (found : ctx.kernel.pipe? id = some q) (empty : q.isEmpty = true) (addr len : Nat)
    (ran : (Syscalls.Pipe.resumeRead file [⟨addr,len⟩] len).run ctx = .ok (out,final)) :
    EmptyRead ctx.kernel final.kernel id q out := by
  unfold Syscalls.Pipe.resumeRead at ran
  rw [StateT.run_bind,Extra.KernelStop.held_pipe_run atFile target,ok_bind'] at ran
  exact emptyRead_pass current found empty file opened addr len false ran

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
