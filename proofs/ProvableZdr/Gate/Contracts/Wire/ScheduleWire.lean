import ProvableZdr.Gate.Proof.Successor

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Scheduling the selected init task in user mode or at a pending syscall
returns the same machine. The trace still gains one edge. -/
abbrev scheduleEdge (s : KernelState) := Edge.mk s (.schedule pid1) s []

theorem schedule_frame (h : List Edge) (s : KernelState) : WrapperFrame installed h (scheduleEdge s) := by
  let e := scheduleEdge s
  have call : e.call = none := rfl
  have who : e.actor = some pid1 := rfl
  have empty : e.events = [] := rfl
  have ns := nsm_silent (e := e) rfl
  have same (a : Monitor) : observe installed a e = a := by
    simp [observe,call,empty,ns,Id.run,bind,pure,forIn]; rfl
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ x => x,?_,?_,?_,rfl⟩
  · simp only [siteAt,scheduleEdge,List.foldl_append,List.foldl_cons,List.foldl_nil]
    cases enterSite s <;> rfl
  · change monAt installed (h ++ [e]) = _
    simp [monAt,monitor,List.foldl_append,same]
  · change rxAt installed (h ++ [e]) = _
    simp [rxAt,received,List.filterMap_append,call,who,empty,ns,bind,Option.bind,guard,failure,Alternative.failure]

private theorem origin_schedule {h pre issued s api live} (old : LastWireCall h pre issued api live) :
    LastWireCall (h ++ [scheduleEdge s]) pre issued api live := by
  apply old.snoc
  · rintro _ ⟨_,bad⟩; contradiction
  · intros; rfl
  · intros; rfl

private theorem pending_schedule {h s d v es c w pre issued old ch f next b j}
    (p : PendingSend installed h ⟨s,d,v,es⟩ c w pre issued old ch f next b j) :
    PendingSend installed (h ++ [scheduleEdge s]) ⟨s,d,v,es⟩ c w pre issued old ch f next b j := by
  have hold := schedule_frame h s
  have ops : vsockOut installed.vsock (history (h ++ [scheduleEdge s])) = vsockOut installed.vsock (history h) := by
    simp [vsockOut,scheduleEdge]
  refine ⟨origin_schedule p.origin,p.pc,?_,p.prepared,?_,p.args,p.fd,?_,p.source,?_,p.oldBoundary,?_,?_,?_,?_,?_,?_⟩
  · exact (congrArg Site.output hold.owner).trans p.owner
  · rw [hold.mon]; exact p.phase
  · rw [ops]; exact p.channel
  · simpa only [framesAt,sessionFrames,ops] using p.completeFrames
  · simpa only [rawAt,ops,hold.mon] using p.prefixBytes
  · rw [hold.mon]; exact p.bounds
  · rw [hold.mon]; exact p.cursor
  · rw [hold.mon]; exact p.replyAttempt
  · rw [hold.mon]; exact p.iterator
  · rw [hold.inputs]; exact p.record

private theorem returnedRead_schedule {h s} (old : ReturnedRead installed h s) :
    ReturnedRead installed (h ++ [scheduleEdge s]) s := by
  obtain ⟨pre,post,callPre,issued,finish,c,ret,p,base,copied,ch,hist,origin,pc,call,tid,nr,result,
    reg,fd,cur,ptr,len,positive,intr⟩ := old.completed
  exact ⟨pre,post ++ [scheduleEdge s],callPre,issued,finish,c,ret,p,base,copied,ch,by simp [hist],
    origin_schedule origin,pc,call,tid,nr,result,reg,fd,cur,ptr,len,positive,fun eq => (schedule_frame h s).cursor (intr eq)⟩

private theorem returnedSend_schedule {h s w finish ret f next} (old : ReturnedSend installed h s w finish ret f next) :
    ReturnedSend installed (h ++ [scheduleEdge s]) s w finish ret f next := by
  have hold := schedule_frame h s
  obtain ⟨pre,callPre,issued,post,oldCursor,atReturn,ch,b,j,c,hist,origin,call,tid,nr,result,pending,done⟩ := old.completed
  refine ⟨⟨pre,callPre,issued,post ++ [scheduleEdge s],oldCursor,atReturn,ch,b,j,c,by simp [hist],
    origin_schedule origin,call,tid,nr,result,pending,?_⟩,old.register,old.docLength,old.checked,
    old.repPath⟩
  intro ok
  simpa only [hold.mon,hold.inputs] using done ok

/-- Transport every pending-call, wrapper, returned-result and attestation
witness across the actual no-op scheduler edge. -/
theorem wire_schedule {h s w} (old : WireRefinement installed h s w) :
    WireRefinement installed (h ++ [scheduleEdge s]) s w := by
  have hold := schedule_frame h s
  have fresh : gateUser s → (∃ i, (scheduleEdge s).decision = .run i) →
      s.RIP.toNat ∉ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites := by
    rintro _ ⟨_,bad⟩; contradiction
  constructor
  · intro header active pc
    obtain ⟨p,base,bytes,ch,addr,cur,live,baseEq,loop,issued⟩ := old.readLoop header active pc
    exact ⟨p,base,bytes,ch,addr,hold.cursor cur,live,baseEq,loop,issued⟩
  · intro d v es c edge site call tid nr
    obtain ⟨pre,issued,p,base,bytes,ch,origin,pc,cur,fd,baseEq,ptr,len⟩ :=
      old.reading d v es c (hold.owner ▸ site) call tid nr
    exact ⟨pre,issued,p,base,bytes,ch,origin_schedule origin,pc,hold.cursor cur,fd,baseEq,ptr,len⟩
  · intro active pc
    obtain ⟨ch,f,next,b,j,send⟩ := old.prepared active pc
    exact ⟨ch,f,next,b,j,hold.prepared send send.kindAtCall⟩
  · intro d v es c edge site call tid nr
    obtain ⟨pre,issued,oldCursor,ch,f,next,b,j,p⟩ := old.sending d v es c (hold.owner ▸ site) call tid nr
    exact ⟨pre,issued,oldCursor,ch,f,next,b,j,pending_schedule p⟩
  · exact old.readWrapper.advance hold id id fresh (fun _ => rfl)
  · exact old.writeWrapper.advance hold id id fresh (fun _ => rfl)
  · intro active site pc
    exact returnedRead_schedule (old.returnedRead active (hold.owner ▸ site) pc)
  · intro active site pc
    obtain ⟨finish,ret,f,next,returned⟩ := old.returnedSend active (hold.owner ▸ site) pc
    exact ⟨finish,ret,f,next,returnedSend_schedule returned⟩
  · intro active lo hi
    rw [hold.mon,hold.inputs]
    exact old.record active lo hi
  · intro key site phase
    rw [hold.mon] at phase
    have keyAt := old.attested key (hold.owner ▸ site) phase
    obtain ⟨pre,z,post,raw,doc,hist,seen,found,secret⟩ := keyAt.atResponse
    exact ⟨⟨pre,z,post ++ [scheduleEdge s],raw,doc,by simp [hist],seen,found,secret⟩,
      hold.inputs ▸ keyAt.derived,keyAt.scalarSize,keyAt.scalar⟩

end ProvableZdr.Gate.Proof.GateCase
