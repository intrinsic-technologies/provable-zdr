import ProvableZdr.Gate.Proof.Sub.ForkEndSource.AtWrite
import ProvableZdr.Gate.Proof.Sub.ForkEndSource.CloseNumber
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkWriteReply

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser CallSetup

private theorem ends_at_inputClose {h s w f input fd keys i q output status}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40340e)
    (pending : Launch.PendingPipeClose input fd s)
    (phase : (monAt installed h).session.phase = .starting keys i)
    (row : (monAt installed h).attempts[i]? = some q) (size : q.pipes.size = 3)
    (pi : q.pipes[0]? = some input) (po : q.pipes[1]? = some output) (ps : q.pipes[2]? = some status) :
    ForkEnds s input output status := by
  obtain ⟨pre,e,tail,a,g,id,n,count,ks,j,old,cut,top,pc,d,write,ph,rec,slot,_,now,afterQ,keep⟩ :=
    inputWrite_at_pendingClose inv src head cont pending
  obtain ⟨rfl,rfl⟩ := Spec.Gate.Phase.starting.inj (phase.symm.trans now)
  cases Option.some.inj (row.symm.trans afterQ)
  cases Option.some.inj (pi.symm.trans slot)
  obtain ⟨_,prior⟩ := Pid1FdSources.inv_at inv cut
  have before := Pid1FdSources.src_at src cut
  have «ends» := forkEnds_at_inputWrite prior before top pc write ph rec size pi po ps
  exact ends.keep fun _ hit kind => keep.files
    (inputWrite_reply_files prior before.machine write (d ▸ Pid1FdSources.step_at inv cut) hit kind) kind

/-- The pending PID 1 fork carries the reader and writer descriptions for the
three pipes named by its active attempt. -/
theorem forkEndSource : ForkEndSource := by
  intro h s w inv src call pending nr p monitor
  obtain ⟨q,_,_,_,_,active,record,_,_,_,pi,po,ps,_⟩ := monitor
  obtain ⟨pre,e,tail,a,f,input,fd,keys,old,cut,endFiles⟩ :=
    inputClose_files_at_fork inv src pending nr active record
  obtain ⟨_,prior⟩ := Pid1FdSources.inv_at inv cut.split
  have earlier := Pid1FdSources.src_at src cut.split
  have ident := Option.some.inj ((cut.pipes ▸ pi).symm.trans cut.first)
  cases ident
  have «ends» := ends_at_inputClose prior earlier cut.head cut.caller cut.pending cut.phase cut.record
    cut.size cut.first (cut.pipes ▸ po) (cut.pipes ▸ ps)
  have three := inputClose_number prior earlier cut.head cut.caller cut.pending
  apply ends.keep
  intro n file id mem slot target
  have ne : n ≠ fd := by
    intro eq
    rw [eq.trans three] at mem
    exact (by decide : 3 ∉ ([2,4,5,7] : List Nat)) mem
  exact endFiles (inputClose_files prior earlier.machine cut.pending
    (cut.decision ▸ Pid1FdSources.step_at inv cut.split) ne slot target) target

end ProvableZdr.Gate.Proof.Sub.ChildSetup
