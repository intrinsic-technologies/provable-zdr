import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkDeadline
import ProvableZdr.Gate.Proof.Pid1Prov.PrepFork
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSpillHistory
import ProvableZdr.Gate.Proof.Machine.Extra.ForkSeed

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser CallSetup Pid1Prov Extra.ChildTrack Sub.Kept

/-- A completed input close retains the setup flag of this same attempt. -/
theorem forkMonitor_of_inputClose {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (clean : ∀ {pre close tail f input fd keys i q}, h = pre ++ close :: tail →
      (callStack pre).head? = some f → f.continuation = 0x40340e →
      Launch.PendingPipeClose input fd close.before → (monAt installed pre).session.phase = .starting keys i →
      (monAt installed pre).attempts[i]? = some q → q.pipes.size = 3 → q.pipes[0]? = some input →
      q.setupFailed = false) :
    ∃ i req weights input output status,
      (∀ fd, MonitorAtFork h ⟨i,req,weights,input,output,status,fd⟩) ∧
      s.external.pipeHasWriter input = false := by
  obtain ⟨front,read,tail,cut,on,pc,_,clear,monitor⟩ := monitorChannels_at_fork_of_table inv src pending nr
  obtain ⟨v,arch⟩ := inv.prefix front.length read (by simp [cut])
  have prior : Invariant installed front read.before v := by simpa [cut] using arch
  have earlier := src_prefix src cut
  have stages : PreparationHistory front := preparationHistory_of_source prior earlier
  have pointer := (configWords_at_read_of_table prior earlier stages on pc).1
  have offset := ForkDeadline.replyOffset prior earlier on pc
  obtain ⟨f,cont,pre,close,body,_,keys,i,q,next,input,fd,split,head,_,_,write,ph,row,size,first,
      phNext,rowNext,_,flag,_,_⟩ :=
    closedInput_at_config_of_table prior earlier stages ⟨_,Control.activeContext on.1 on.2,pc⟩ clear
  have good := clean (tail := body ++ read :: tail) (by simp [cut,split]) head cont write ph row size first
  have passed : ActiveSetupPassed front := by
    intro j other active atQ
    cases Option.some.inj (active.symm.trans (Launch.monAt_starting_invariants prior.endpoint.monitor phNext).2.1)
    cases Option.some.inj (atQ.symm.trans rowNext)
    exact flag.trans good
  have starting := (prepJoinChecks_of_table (preparationHistory_of_source inv src cut) on).1 pc
  obtain ⟨j,pipe,out,status,req,weights,rec,ks,kill,reply,act,atQ,forking,sampled,noChild,one,two,three,request⟩ :=
    monitor starting passed pointer offset
  obtain ⟨j',rec',pipe',_,_,act',row',one',_,_,closed⟩ := inputWriterClosed_at_fork inv src pending nr
  cases Option.some.inj (act.symm.trans act')
  cases Option.some.inj (atQ.symm.trans row')
  cases Option.some.inj (one.symm.trans one')
  exact ⟨j,req,weights,pipe,out,status,
    fun _ => ⟨rec,ks,j,kill,reply,act,atQ,forking,sampled,noChild,one,two,three,request⟩,closed⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
