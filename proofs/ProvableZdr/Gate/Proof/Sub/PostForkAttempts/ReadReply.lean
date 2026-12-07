import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadHandler
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ScalarInput

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Contracts Receive Pid1OpenSites.Launch HandlerWalks

theorem PipeResult.observe {h w e i q c n id bs k post v task}
    (input : ScalarInput h w e i q c n id bs) (returned : v.toInt = n)
    (physical : PipeResult k post id c.args.arg2.toNat v) (start : k.pipes = e.before.external.pipes)
    (stop : e.after.external.pipes = post.pipes) (found : e.after.external.task? pid1 = some task)
    (home : task.space = ⟨0⟩) (spaces : e.after.external.spaces = post.spaces)
    (back : e.after.external.backing = post.backing) :
    ReadEffect e.before e.after id bs := by
  obtain ⟨xs,sz,queue,eof,memoryAt⟩ := physical.read
  have count := Option.some.inj (input.result.symm.trans (Attempt.returned_count input.read.bytes))
  have len : xs.length = bs.size := by rw [sz,returned,count]; rfl
  have asList : xs = bs.toList := by
    cases xs with
    | nil =>
      have empty : bs = ByteArray.empty := ByteArray.size_eq_zero_iff.mp len.symm
      rw [empty,packed_list]; rfl
    | cons b rest =>
      have read := memoryAt e.after task (by simp) found home spaces back
      rw [sz,returned] at read
      have result : memory e.after pid1 c.args.arg2.toNat n.toNat = some bs := by
        simpa [returnedBytes,input.result,input.read.result,input.cs.tid,guard] using input.read.bytes
      have eq := congrArg ByteArray.toList (Option.some.inj (read.symm.trans result))
      simpa [packed_list,octets] using eq
  have pre : Llama2c.pipeBytes e.before id = queueBytes k id := by
    simp only [Llama2c.pipeBytes,queueBytes,KernelData.pipe?,start]
  have «ends» : Llama2c.pipeBytes e.after id = queueBytes post id := by
    simp only [Llama2c.pipeBytes,queueBytes,KernelData.pipe?,stop]
  refine ⟨?_,?_,?_⟩
  · rw [pre,«ends»,←asList]; exact queue
  · rw [«ends»]; exact fun z => eof (List.length_eq_zero_iff.mp (len.trans z))
  · intro other ne
    simpa only [KernelData.pipe?,stop,←start] using physical.otherPipes other ne

/-- Invert a successful issued scalar read through dispatch and normal completion.
The pipe is readable and the observer reports exactly the prefix removed. -/
theorem scalarEffectReply {h s w u es a c i q n id bs file}
    (input : ScalarInput h w ⟨s,.reply a,u,es⟩ i q c n id bs)
    (atFile : (Edge.mk s (.reply a) u es).callFile c = some file) (target : file.target = .pipe id) :
    file.Readable ∧ ReadEffect s u id bs := by
  have inv := input.invariant
  have mi := inv.machineInv
  have cs := input.cs
  obtain ⟨r,dispatch,finish⟩ := Proof.Files.pid1_dispatch inv.endpoint.pid1Process input.step cs.call cs.tid
  obtain ⟨ref,pending,num,args,observed⟩ := Attempt.call_reply (e := ⟨s,.reply a,u,es⟩) rfl cs.call
  have p : KernelData.PendingSyscall s.external pid1 := cs.tid ▸ ref
  have nr : c.nr = 0 := input.nr
  obtain ⟨row,phase,selected⟩ := Attempt.ref_task ref
  have sel := selected.trans (congrArg some cs.tid)
  change s.external.current = some pid1 at sel
  have found : s.external.task? pid1 = some ref.task := cs.tid ▸ row
  have pipe := pipeFd_of_reply_file ref atFile target
  have span := readSpan inv found (.inl phase) (num.symm.trans nr)
  rw [← args] at span
  have typed : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
      (Engine.syscallArguments ref.entry.context) a (Engine.cpuInfo P) = .ok r := by
    simpa only [num,args,BitVec.ofNat_toNat,BitVec.setWidth_eq] using dispatch
  have init := (Fields.Pid1.replyHandler_transfer inv mi ref pending
    (by rw [← num,nr]; decide) typed).1
  rw [nr] at dispatch
  have delivery := Proof.Files.DeliveryReady.of_process inv.endpoint.pid1Process mi.defaultActions
  have targets := KernelFrame.callerTargets mi p
  obtain ⟨handled,normal⟩ := Handlers.read delivery mi.sockets targets dispatch
  have noExit := (read_dispatch_copy pipe inv.endpoint.noKvm dispatch).1
  cases how : r.outcome with
  | blocked =>
    obtain ⟨t,w,atT,parked⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ParentReadFirst
      ProvableZdr.Gate.Proof.read_parked_phase) p targets mi.sockets dispatch how
    have unset := Attempt.complete_blocked how (fun t' other => by
      cases Option.some.inj (other.symm.trans atT); exact ⟨_,_,parked⟩) finish
    rw [cs.tid,unset,Option.map_none,input.result] at observed
    contradiction
  | exits => exact (noExit how).elim
  | restores ctx fp => exact (normal.1 ctx fp how).elim
  | executes entry stack => exact (normal.2 entry stack how).elim
  | returns v =>
    have quiet (t) (present : r.kernel.task? c.tid = some t) := init.quiet.not_pending (cs.tid ▸ present)
    have value := (Cleanup.completed_reply_observation cs.call how quiet (cs.tid ▸ finish)).1
    have eq := Option.some.inj (value.symm.trans input.result)
    have nonneg : 0 ≤ v.toInt := eq ▸ input.read.result
    let start : Context := ⟨s.external,a,[],none,Engine.cpuInfo P⟩
    have checked := read_native_storage (c := {start with failedGrowths := some []})
      (BssSpaceReady.of_inv inv sel) found phase (Files.Read.Arguments.decode c.args) pipe span
    obtain ⟨last,ran,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release
      (body := fun a => growingStacks (Files.Read.execute (Files.Read.Arguments.decode a))) rfl dispatch
    obtain ⟨mid,actual,same⟩ := first_run_of_no_growth (c := start) (fun _ _ _ _ => checked.no_growth) ran
    have clean := (checked.ok actual).clean inv.endpoint.noKvm
    have endR := (release (same ▸ clean)).trans same
    rw [how] at actual
    have descriptor : descriptorFile? s pid1 (c.args.arg1.setWidth 32).toNat = some file := by
      simpa [Edge.callFile,cs.tid] using atFile
    simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at descriptor
    obtain ⟨t,tAt,table,tableAt,entry,slot,openFile⟩ := descriptor
    have atTable : s.external.currentFileTable? = some table := by
      simp [KernelData.currentFileTable?,KernelData.currentTask?,sel,tAt,tableAt]
    obtain ⟨access,physical⟩ := readHandler (.of_selected inv sel) ⟨_,_,atTable,slot,openFile⟩
      target input.read.count nonneg span actual
    have ready := handled.ready delivery
    have completion := KernelFrame.completion ready normal.1 finish
    have stored := completion.stored (mi.childCalls.rseq.of_replied (u := {s with external := r.kernel}) handled.replied)
    obtain ⟨live,_,_,_⟩ := Cleanup.completed_reply_value how quiet (cs.tid ▸ finish)
    rw [cs.tid] at live
    obtain ⟨endTask,endAt,_⟩ := Option.map_eq_some_iff.mp live
    obtain ⟨midTask,during,late⟩ := completion.child.tasks pid1 endTask endAt
    obtain ⟨old,atOld,home,_⟩ := handled.replied.tasks pid1 midTask during
    have finalHome := late.1.trans (home.trans (inv.endpoint.refined.machine.images.taskSpace old atOld))
    refine ⟨access,PipeResult.observe input eq physical rfl ?_ endAt finalHome ?_ ?_⟩
    · have pipes := congrArg KernelData.pipes stored.fields
      rw [← endR]; exact pipes
    · rw [← endR]; exact stored.spaces
    · rw [← endR]; exact stored.backing

theorem outputReadReply {h s w u es a c i q n id bs file}
    (input : OutputInput h w ⟨s,.reply a,u,es⟩ i q c n id bs)
    (atFile : (Edge.mk s (.reply a) u es).callFile c = some file) (target : file.target = .pipe id) :
    file.Readable ∧ Llama2c.pipeBytes s id = bs.toList ++ Llama2c.pipeBytes u id ∧
      (bs.size = 0 → Llama2c.pipeBytes u id = []) := by
  obtain ⟨access,effect⟩ := scalarEffectReply input.scalar atFile target
  exact ⟨access,effect.consume,effect.eof⟩

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
