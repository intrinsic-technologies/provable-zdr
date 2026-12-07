import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkWritePipes
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkPipeTest
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkWriteSetup
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.FreshPipe

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Pid1FdSources PipeSlots Pid1OpenSites.Marker

/-- The selected pending pipe2's buffer identifies its stage and earlier monitor slots. -/
theorem allocation_prior {h s w} (which : Launch.Pipe2Which)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (pend : Launch.PendingPipe2 which.fildes which.retPC s) : which.priorMon h s := by
  obtain ⟨call,found,nr,buf,_⟩ := pend.call
  obtain ⟨_,other,_,otherCall,prior⟩ := pending_allocation inv src call nr
  obtain ⟨c,hit,_,otherBuf,_⟩ := otherCall.call
  cases Option.some.inj (hit.symm.trans found)
  have eq := buf.symm.trans otherBuf
  cases which <;> cases other <;> first | exact prior | contradiction

/-- The third pipe2's successful reply, with the exact monitor and kernel tables
carried from its target all the way to the pending input write. -/
theorem thirdPipe_at_write {h s w f input fd count}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40337e)
    (write : Launch.PendingPipeWrite input fd count s) :
    ∃ pre e tail a g, h = pre ++ e :: tail ∧ (callStack pre).head? = some g ∧
      g.continuation = Launch.Pipe2Which.third.retPC ∧ e.decision = .reply a ∧
      Launch.PendingPipe2 Launch.Pipe2Which.third.fildes Launch.Pipe2Which.third.retPC e.before ∧
      e.after.regValue .rax = 0 ∧ PrepKeeps (pre ++ [e]) h e.after s := by
  obtain ⟨g,x,body,_,cut,prior,earlier,sel,pc,keep⟩ := pendingWrite_after_statusTest inv src head cont write
  obtain ⟨pre,e,tail,a,fr,split,top,ret,dec,pend,zero,saved⟩ :=
    pipeReply_at_fall .third prior earlier sel (congrArg BitVec.toNat pc)
  exact ⟨pre,e,tail ++ x :: body,a,fr,by simp [cut,split],top,ret,dec,pend,zero,saved.trans keep⟩

theorem statusFresh_at_write {h s w f input fd count}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40337e)
    (write : Launch.PendingPipeWrite input fd count s) : Fresh h s := by
  obtain ⟨pre,e,tail,a,_,cut,_,_,dec,pend,_,keep⟩ := thirdPipe_at_write inv src head cont write
  obtain ⟨_,prior⟩ := inv_at inv cut
  have earlier := src_at src cut
  obtain ⟨_,after,next⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src cut
  have ran := step_at inv cut
  rcases e with ⟨t,d,u,es⟩
  change d = .reply a at dec
  subst d
  exact Fresh.of_same keep.session keep.attempts keep.pipes (Fresh.pipe2_third prior earlier.machine after
    next.machine pend (allocation_prior .third prior earlier pend) ran)

/-- The pending input close has the same empty status pipe as the preceding input write. -/
theorem statusFresh_at_close {h s w f input fd} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40340e)
    (close : Launch.PendingPipeClose input fd s) {keys i q id}
    (phase : (monAt installed h).session.phase = .starting keys i)
    (rec : (monAt installed h).attempts[i]? = some q) (first : q.pipes[0]? = some input)
    (status : q.pipes[2]? = some id) : id ≠ input ∧ Llama2c.pipeBytes s id = [] := by
  have active := (Launch.monAt_starting_invariants inv.endpoint.monitor phase).2.1
  obtain ⟨pre,e,_,_,fr,n,count,ks,cut,top,ret,_,write,ph,row,_,other⟩ :=
    pendingClose_writePipes inv src head cont close active rec first
  obtain ⟨_,prior⟩ := inv_at inv cut
  obtain ⟨apart,empty⟩ := statusFresh_at_write prior (src_at src cut) top ret write ks i q id ph row status
  have diff : id ≠ input := fun eq => apart (eq ▸ first)
  exact ⟨diff,(other id diff).trans empty⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
