import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import ProvableZdr.Gate.TraceProofs.ChildReplyHandlers

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUser.Machine
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

private def callBody (call : FileDescriptorCall) (raw : RawArguments) : SysM Outcome :=
  match call with
  | .read => growingStacks (Read.execute (Read.Arguments.decode raw))
  | .readv => growingStacks (Readv.execute (Readv.Arguments.decode raw))
  | .seek => Outcome.returns <$> Lseek.execute (Lseek.Arguments.decode raw)
  | .close => Outcome.returns <$> Close.execute (Close.Arguments.decode raw)

/-- A failed fdget returns EBADF before inspecting the packet, including when the slot
exists but its open-file description is absent. -/
private theorem failedFdget {m : KernelState} {tid t e} (site : StartupCall.Pending m tid t e)
    (rows : ChildFdRows tid m.external) (mapped : m.external.currentSpace?.isSome = true)
    (call : FileDescriptorCall) (raw : RawArguments)
    (missing : descriptorFile? m tid (raw.arg1.setWidth 32).toNat = none)
    (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute m.external call.number raw answers cpu =
      if answers = [] then .ok ⟨.returns Errno.EBADF.result,m.external,[]⟩ else .error (.input .extra) := by
  obtain ⟨_, table, taskAt, tableAt, _⟩ := rows
  cases Option.some.inj (site.found.symm.trans taskAt)
  have files : m.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?,KernelData.currentTask?,site.current,site.found,tableAt]
  let fd := (raw.arg1.setWidth 32).toNat
  have notOpen (entry : DescriptorEntry) (atFd : table.descriptors.get? fd = some entry) :
      m.external.openFiles.openFiles.get? entry.openFileId = none := by
    dsimp only [fd] at atFd
    simpa only [descriptorFile?,site.found,Option.bind_eq_bind,Option.bind_some,tableAt,atFd] using missing
  have lookup (context : Context) : (descriptorContext? m.external table (raw.arg1.setWidth 32).toNat).run context = pure (none,context) := by
    cases atFd : table.descriptors.get? (raw.arg1.setWidth 32).toNat with
    | none => exact descriptorContext_run_none _ _ _ _ atFd
    | some entry => exact descriptorContext_run_dangling _ _ _ _ _ atFd (notOpen entry atFd)
  obtain ⟨space,selected⟩ := Option.isSome_iff_exists.mp mapped
  let ctx : Context := ⟨m.external,answers,[],none,cpu⟩
  have ran : (callBody call raw).run ctx = .ok (.returns Errno.EBADF.result,ctx) := by
    cases call with
    | close | seek =>
      simp only [callBody,ctx,Close.execute,Close.Arguments.decode,Lseek.execute,
        Lseek.Arguments.decode,getFileTable,StateT.run_map,StateT.run_bind,StateT.run_get,pure_bind,files,
        StateT.run_pure,lookup] <;> rfl
    | read =>
      have inner : (Read.execute (Read.Arguments.decode raw)).run {ctx with failedGrowths := some []} =
          .ok (.returns Errno.EBADF.result,{ctx with failedGrowths := some []}) := by
        simp only [ctx,Read.execute,Read.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,
          StateT.run_get,pure_bind,files,selected,StateT.run_pure,lookup]
        rfl
      exact growingStacks_run_ok _ ctx _ _ inner
    | readv =>
      have inner : (Readv.execute (Readv.Arguments.decode raw)).run {ctx with failedGrowths := some []} =
          .ok (.returns Errno.EBADF.result,{ctx with failedGrowths := some []}) := by
        simp only [ctx,Readv.execute,Readv.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,
          StateT.run_get,pure_bind,files,selected,StateT.run_pure,lookup]
        rfl
      exact growingStacks_run_ok _ ctx _ _ inner
  have wraps : Syscalls.execute m.external call.number raw answers cpu =
      runOutcome m.external answers (withDriverReleaseOnReturn (callBody call raw)) cpu := by cases call <;> rfl
  exact wraps.trans (runOutcome_release_rest _ _ answers answers _ _ ran site.kvm.allKvmReferenced
    (by simp [KernelData.currentTask?,site.current,site.found]))

/-- A missing descriptor on the standalone side is missing on both sides of a recorded site. -/
theorem missingReplyPairOfReturn {run loaded j s jt st e answers finish events}
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (event : Engine.step P s (.reply answers) =
      .next (replyAfter s run.tid s.external st e Errno.EBADF.result) [] → j.Current_Event = .No_Event)
    (call : FileDescriptorCall) (number : e.context.get .rax &&& 0xffffffff = call.number)
    (used : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat ∈ [0,1,2,3,4])
    (missing : descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) : ReplyPair run j s finish answers events := by
  have jointMissing := site.targets _ used
  rw [missing] at jointMissing
  have absent : descriptorFile? j run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = none :=
    Option.map_eq_none_iff.mp jointMissing
  obtain ⟨a,b,_,ja,sb,_⟩ := site.related.ext.pages
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  let se : PendingEntry s run.tid st e := ⟨site.solo.current,site.solo.found,site.solo.phase,site.solo.filters⟩
  have left := failedFdget site.joint site.related.ext.extra.jointFds (Option.isSome_of_eq_some ja)
    call _ absent answers profileCpu
  have right := failedFdget site.solo site.related.ext.extra.soloFds (Option.isSome_of_eq_some sb)
    call _ missing answers profileCpu
  obtain ⟨r,accepted,_⟩ := je.accepted actual
  rw [number,left] at accepted
  split at accepted
  next empty =>
    have returned {m : KernelState} {t} (pending : StartupCall.Pending m run.tid t e)
        (raw : Syscalls.execute m.external call.number (Engine.syscallArguments e.context) answers profileCpu =
          .ok ⟨.returns Errno.EBADF.result,m.external,[]⟩) :
        ReturningReply m run.tid e answers m.external t e Errno.EBADF.result [] :=
      ⟨number ▸ raw, pending.current,pending.found,pending.phase,pending.quiet,pending.refresh,areasKept_of_memory rfl rfl⟩
    obtain ⟨picked,solo,same,_⟩ := pair_returning_reply je se
      (returned site.joint (by simpa [empty] using left))
      (returned site.solo (by simpa [empty] using right)) (by decide) site.related.ext.sink site.related.ext.sink
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (picked.symm.trans actual)
    exact ⟨_,solo,same,returned_live site.related site.related.ext site.joint.found site.solo.found (event solo) site.files⟩
  next => contradiction

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
