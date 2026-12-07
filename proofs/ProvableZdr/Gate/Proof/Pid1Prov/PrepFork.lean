import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Pid1Prov.ForkCloseSample

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser

/-- At PID 1's pending fork the monitor's active attempt already carries the
three channels of the authenticated request, the sampled time and an empty child slot. -/
theorem sampledChannels_at_fork {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57) :
    ∃ i q input output status req weights, (monAt installed h).active = some i ∧
      (monAt installed h).attempts[i]? = some q ∧ q.pipes[0]? = some input ∧ q.pipes[1]? = some output ∧
      q.pipes[2]? = some status ∧ ChildFds.ForkRequest h i req weights ∧ q.t.isSome = true ∧
      q.child = none ∧ q.inputClosed = true ∧ ∀ t, q.t = some t → q.setupFailed = false → ¬ DeadlinesOverflowAt t →
        ∃ keys kill reply, (monAt installed h).session.phase = .forking keys i kill reply := by
  obtain ⟨i,q,input,output,status,req,weights,v,active,atQ,first,second,third,request,time,empty,closed,phase⟩ :=
    forkChannels_from_close_of_table inv src (preparationHistory_of_source inv src) pending nr
  exact ⟨i,q,input,output,status,req,weights,active,atQ,first,second,third,request,by rw [time]; rfl,
    empty,closed,fun _ eq => Option.some.inj (time.symm.trans eq) ▸ phase⟩

/-- The last writer of this authenticated request's input pipe is already gone
when the fork is pending, before the child gets its descriptor table. -/
theorem inputWriterClosed_at_fork {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57) :
    ∃ i q input req weights, (monAt installed h).active = some i ∧ (monAt installed h).attempts[i]? = some q ∧
      q.pipes[0]? = some input ∧ ChildFds.ForkRequest h i req weights ∧ q.inputClosed = true ∧
      s.external.pipeHasWriter input = false := by
  obtain ⟨i,q,input,_,_,req,weights,_,active,record,first,_,_,request,_,_,closed,gone,_⟩ :=
    forkChannels_with_writer_of_table inv src (preparationHistory_of_source inv src) pending nr
  exact ⟨i,q,input,req,weights,active,record,first,request,closed,gone⟩

end ProvableZdr.Gate.Proof.Pid1Prov
