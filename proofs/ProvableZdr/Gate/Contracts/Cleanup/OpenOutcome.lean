import ProvableZdr.Gate.Contracts.Cleanup.Contents
import ProvableZdr.Gate.Proof.Files.OpenTables
import ProvableZdr.Gate.Contracts.Cleanup.RetryHistory
import ProvableZdr.Gate.Contracts.Cleanup.PauseGuard

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem direct_result {α} {body : SysM α} {ctx last : Context} {value}
    (direct : body.run {ctx with failedGrowths := some []} = .ok (value,last)) :
    (growingStacks body).run ctx = .ok (value,{last with failedGrowths := ctx.failedGrowths}) := by
  unfold growingStacks
  dsimp only [StateT.run]
  conv => lhs; whnf
  rw [direct]

/-- The successful normalized handler installs a close-on-exec descriptor on
the emptied model file. The error arm includes a failure after changing size. -/
theorem truncate_handler_outcome {h s w} (inv : Invariant installed h s w) (hist : h ≠ [])
    {ctx last : Context} {value} (kernel : ctx.kernel = s.external) (current : s.external.current = some pid1)
    (present : ∀ md, s.external.fileSystem.metadata.get? 7 = some md → ModelContentsPresent s.external)
    (ran : truncateRequest.execute.run ctx = .ok (value,last)) :
    (∃ fd table t id, value = BitVec.ofNat 64 fd ∧
      (∃ pages, last.kernel.fileSystem.contents.get? 7 = some (.known 0 pages)) ∧
      last.kernel.fileTable? table = some t ∧ t.descriptors.get? fd = some ⟨id,true⟩ ∧
      last.kernel.openFiles.openFiles.get? id = some ⟨.file 7,0,Open.openStatus truncateRequest.flags⟩) ∨
    (∃ err : Errno, value = err.result ∧
      (last.kernel = s.external ∨ last.kernel = s.external.truncateFileContents 7 0)) := by
  obtain ⟨rs,choice,⟨mid,raw⟩,actual,out⟩ := Files.open_run_effect ran
  obtain ⟨_,t,ht,_,fileId,space,table,_⟩ := Files.open_resources_of_ok raw
  rw [kernel] at ht space table
  have found : s.external.task? pid1 = some t := by simpa [KernelData.currentTask?,current] using ht
  have side := inv.endpoint.refined.machine.images.taskSpace t found
  have vm : s.external.space? ⟨0⟩ = some rs.space := by simpa [KernelData.currentSpace?,ht,side] using space
  have tbl : ctx.kernel.fileTable? rs.fileTableId = some rs.fileTable := by
    simpa [kernel,fileId,KernelData.currentFileTable?,ht] using table
  have target : ∀ path, Open.prepare ctx.kernel rs truncateRequest = .ready path → ∀ file md,
      Open.lookup ctx.kernel rs truncateRequest path = .existing file md → file = 7 ∧ md.kind = .regular ∧
      ctx.kernel.fileSystem.isDeviceNode file = false ∧ (ctx.kernel.fileSystem.contents.get? file).isSome = true := by
    rw [kernel]
    intro path copied file md lookup
    obtain ⟨id,metadata,regular,node⟩ := truncate_lookup_model inv hist vm (path := path) copied lookup
    exact ⟨id,regular,node,id ▸ present _ metadata⟩
  rcases truncate_choice_outcome tbl target choice with ⟨fd,v,empty,tab,id,htab,desc,file⟩ | ⟨err,v,state⟩
  · exact .inl ⟨fd.descriptor,rs.fileTableId,tab,id,out.trans v,actual ▸ empty,actual ▸ htab,desc,actual ▸ file⟩
  · exact .inr ⟨err,out.trans v,by simpa only [actual,kernel] using state⟩

/-- For a successful handler attempt on the measured path, the actual reply
successor retains the zero-length file through driver release and rseq. -/
theorem truncate_reply_empty {h s w u answers es c value last} (inv : Invariant installed h s w)
    (hist : h ≠ []) (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (request : (Open.Arguments.decode c.args).toRequest = truncateRequest)
    (present : ∀ md, s.external.fileSystem.metadata.get? 7 = some md → ModelContentsPresent s.external)
    (direct : truncateRequest.execute.run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ = .ok (value,last))
    (positive : 0 ≤ value.toInt) : ∃ pages, u.external.fileSystem.contents.get? 7 = some (.known 0 pages) := by
  have current := (Files.actor_of_call observed).trans (congrArg some pid)
  obtain ⟨r,dispatch,done⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step observed pid
  rw [nr] at dispatch
  have tasks := (Files.open_dispatch_tables dispatch).1
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
    growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨v,after,space,post,run,out,sweep,eq⟩ := Files.dispatch_return which dispatch
  change (growingStacks (Open.Arguments.decode c.args).toRequest.execute).run _ = _ at run
  rw [request,direct_result (ctx := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩) direct] at run
  have lastEq := congrArg (fun p : BitVec 64 × Context => p.2.kernel) (Except.ok.inj run)
  have frame := Files.quiet_complete_frame out (fun _ got =>
    inv.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?,tasks] using got)) done
  rw [frame.filesystem,eq,(Files.driver_frame sweep).2.1,←lastEq]
  rcases truncate_handler_outcome inv hist rfl current present direct with ⟨_,_,_,_,_,empty,_⟩ | ⟨err,val,_⟩
  · exact empty
  · rw [val] at positive
    obtain ⟨lo,hi⟩ := err.property
    change 0 ≤ (BitVec.ofInt 64 (-(err.val : Int))).toInt at positive
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)] at positive
    omega

end ProvableZdr.Gate.Proof.Cleanup
