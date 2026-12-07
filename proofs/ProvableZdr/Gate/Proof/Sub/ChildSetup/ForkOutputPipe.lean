import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkAllocationRecord
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkPreviousPipe
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkStatusPipe

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Pid1FdSources

/-- Read a successful allocation backwards from the later starting attempt. The
same kernel pipe is inserted into the table and appended to the monitor record. -/
theorem allocation_at_cut {h s w pre e tail a keys i q} (which : Launch.Pipe2Which)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cut : h = pre ++ e :: tail) (dec : e.decision = .reply a)
    (pend : Launch.PendingPipe2 which.fildes which.retPC e.before) (zero : e.after.regValue .rax = 0)
    (keep : PrepKeeps (pre ++ [e]) h e.after s)
    (phase : (monAt installed h).session.phase = .starting keys i) (rec : (monAt installed h).attempts[i]? = some q) :
    ∃ old, (monAt installed pre).session.phase = .starting keys i ∧ (monAt installed pre).attempts[i]? = some old ∧
      q.pipes = old.pipes.push e.before.external.freshPipe ∧ q.setupFailed = old.setupFailed ∧
      s.external.pipes = e.before.external.pipes.insert e.before.external.freshPipe {} := by
  obtain ⟨_,prior⟩ := inv_at inv cut
  have earlier := src_at src cut
  obtain ⟨_,after,next⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src cut
  have step := step_at inv cut
  rcases e with ⟨t,d,u,es⟩
  change d = .reply a at dec
  subst d
  obtain ⟨ks,j,old,new,ph,row,ph',row',pushed,flag⟩ :=
    successfulAllocation_record which prior earlier after next pend step zero
  rw [keep.session] at phase
  rw [keep.attempts] at rec
  have same := ph'.symm.trans phase
  injection same with kEq iEq
  subst keys i
  cases Option.some.inj (row'.symm.trans rec)
  exact ⟨old,ph,row,pushed,flag,keep.pipes.trans (successfulAllocation_pipes which prior earlier.machine pend step zero)⟩

/-- At the input write, the output from this attempt's second allocation is
distinct from its input and still empty after the third allocation. -/
theorem outputFresh_at_write {h s w f input fd count keys i q output}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40337e)
    (write : Launch.PendingPipeWrite input fd count s)
    (phase : (monAt installed h).session.phase = .starting keys i) (row : (monAt installed h).attempts[i]? = some q)
    (full : q.pipes.size = 3) (first : q.pipes[0]? = some input) (second : q.pipes[1]? = some output) :
    output ≠ input ∧ s.external.pipe? output = some {} := by
  obtain ⟨g,st,_,a,_,cut,_,_,dec,pend,zero,keep⟩ := thirdPipe_at_write inv src head cont write
  obtain ⟨q2,ph2,row2,push3,_,pipes3⟩ := allocation_at_cut .third inv src cut dec pend zero keep phase row
  obtain ⟨_,prior⟩ := inv_at inv cut
  have earlier := src_at src cut
  obtain ⟨k,out,_,b,_,split,_,_,dec2,pend2,zero2,keep2⟩ := previousPipe_at_pending true prior earlier pend
  obtain ⟨q1,ph1,row1,push2,_,pipes2⟩ := allocation_at_cut .second prior earlier split dec2 pend2 zero2 keep2 ph2 row2
  rw [push3,Array.size_push,push2,Array.size_push] at full
  have size1 : q1.pipes.size = 1 := by omega
  have size2 : q2.pipes.size = 2 := by simp [push2,size1]
  rw [push3,Array.getElem?_push,ite_eq_right (by omega),push2,Array.getElem?_push,ite_eq_left size1.symm] at second
  cases Option.some.inj second
  rw [push3,Array.getElem?_push,ite_eq_right (by omega),push2,Array.getElem?_push,ite_eq_right (by omega)] at first
  obtain ⟨_,before⟩ := inv_at prior split
  obtain ⟨id,_,⟨_,_,old,ph,rec,_,inputSlot,_⟩,slot⟩ := allocation_prior .second before (src_at earlier split) pend2
  have same := ph.symm.trans ph1
  injection same with kEq iEq
  subst keys i
  cases Option.some.inj (rec.symm.trans row1)
  cases Option.some.inj ((inputSlot size1).symm.trans first)
  refine ⟨(privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
    ProvableZdr.Gate.Proof.Launch.freshPipe_ne) slot.pipeEmpty,?_⟩
  have outPipe : st.before.external.pipe? out.before.external.freshPipe = some {} := by
    simp [KernelData.pipe?,pipes2]
  have apart := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
    ProvableZdr.Gate.Proof.Launch.freshPipe_ne) outPipe
  simpa [KernelData.pipe?,pipes3,Std.TreeMap.getElem?_insert,apart,Ne.symm apart] using outPipe

theorem outputFresh_at_close {h s w f input fd keys i q output}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40340e)
    (pending : Launch.PendingPipeClose input fd s)
    (phase : (monAt installed h).session.phase = .starting keys i) (rec : (monAt installed h).attempts[i]? = some q)
    (full : q.pipes.size = 3) (first : q.pipes[0]? = some input) (second : q.pipes[1]? = some output) :
    output ≠ input ∧ Llama2c.pipeBytes s output = [] := by
  obtain ⟨pre,e,_,_,fr,n,count,ks,cut,top,ret,_,write,ph,row,_,other⟩ :=
    pendingClose_writePipes inv src head cont pending (Launch.monAt_starting_invariants inv.endpoint.monitor phase).2.1 rec first
  obtain ⟨_,prior⟩ := inv_at inv cut
  obtain ⟨apart,empty⟩ := outputFresh_at_write prior (src_at src cut) top ret write ph row full first second
  exact ⟨apart,(other output apart).trans (by simp [Llama2c.pipeBytes,empty])⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
