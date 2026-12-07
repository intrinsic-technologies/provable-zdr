import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkEnds
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkInputQueue
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkMonitor
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkRequest
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkRoot
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkStatusFd
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkWritePendingClose
import ProvableZdr.Gate.Proof.Sub.ChildSetup.TrackStep

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Contracts.Reply Extra ChildTrack

private theorem opened {s : KernelState} {fd file} (held : descriptorFile? s pid1 fd = some file) :
    ∃ id, s.external.openFiles.openFiles.get? id = some file := by
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at held
  obtain ⟨_,_,_,_,entry,_,atFile⟩ := held
  exact ⟨entry.openFileId,atFile⟩

/-- The outstanding preparation rows at the fork and its archived input close. -/
structure ForkPreparationAtClose (h : List Edge) (s : KernelState) : Prop where
  clean : ∀ {pre close tail f input fd keys i q}, h = pre ++ close :: tail →
      (callStack pre).head? = some f → f.continuation = 0x40340e →
      Launch.PendingPipeClose input fd close.before → (monAt installed pre).session.phase = .starting keys i →
      (monAt installed pre).attempts[i]? = some q → q.pipes.size = 3 → q.pipes[0]? = some input →
      q.setupFailed = false
  «ends» : ForkEndLookups h s
  empty : ∀ {i q pre close tail answers f input fd keys old output status},
      InputCloseAt h s i q pre close tail answers f input fd keys old →
      (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
      old.pipes[1]? = some output → old.pipes[2]? = some status →
        Llama2c.pipeBytes close.before output = [] ∧ Llama2c.pipeBytes close.before status = []

/-- Supply the live endpoints and the queued bytes at the input close. The close witness
identifies the input with the first pipe of the same active attempt. -/
theorem forkPrepared_of_close {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (render : RenderedWrite) (rows : ForkPreparationAtClose h s) :
    ∃ p, MonitorAtFork h p ∧ DescriptorsAtFork s p ∧ FilledAtFork s p ∧ RootCwd s pid1 := by
  obtain ⟨i,req,weights,input,output,status,monitor,gone⟩ := forkMonitor_of_inputClose inv src pending nr rows.clean
  have witness := monitor 7
  obtain ⟨q,ks,j,k,r,active,record,phase,sample,noChild,first,second,third,_⟩ := witness
  obtain ⟨pre,e,tail,a,f,input',fd,keys,old,cut⟩ := inputClose_at_fork inv src pending nr active record
  have same : input = input' := Option.some.inj (first.symm.trans (cut.pipes ▸ cut.first))
  subst input'
  have «ends» := rows.ends (monitor 7)
  obtain ⟨emptyOutput,emptyStatus⟩ := rows.empty cut active record
    (cut.pipes ▸ second) (cut.pipes ▸ third)
  obtain ⟨v,archive⟩ := inv.prefix pre.length e (by simp [cut.split])
  have before : Invariant installed pre e.before v := by simpa [cut.split] using archive
  have earlier := Kept.src_prefix src cut.split
  have write := inputWrite_at_pendingClose before earlier cut.head cut.caller cut.pending
  have activeAtClose := (Launch.monAt_starting_invariants before.endpoint.monitor cut.phase).2.1
  obtain ⟨actual,model,request,queued⟩ := write.row before earlier render activeAtClose cut.record cut.first
  have bytes := pipeBytes_of_push queued
  have birthRequest : ChildFds.ForkRequest h i actual model := cut.split ▸ forkRequest_append request (e :: tail)
  obtain ⟨_,fileI⟩ := opened ends.stdin
  obtain ⟨_,fileO⟩ := opened ends.outputReader
  obtain ⟨_,fileS⟩ := opened ends.statusWriter
  have readerI := ExecPipes.reader_of_openFile (state := s) fileI rfl (by change (Llama2c.pipeFile 0 0).Readable; decide)
  have readerO := ExecPipes.reader_of_openFile (state := s) fileO rfl (by change (Llama2c.pipeFile 0 0).Readable; decide)
  have writerS := ExecPipes.writer_of_openFile (state := s) fileS rfl (by change (Llama2c.pipeFile 0 1).Writable; decide)
  have apart : status ≠ input := fun eq => Bool.noConfusion ((eq ▸ writerS).symm.trans gone)
  obtain ⟨_,found,taskPhase⟩ := pendingSyscall_lookup call
  have separate := (src.extra.pendingFork _ _ found taskPhase nr).2.2.2.2.2.2
  have word := statusWord_at_fork inv src call nr
  refine ⟨⟨i,actual,model,input,output,status,7⟩,
    ⟨q,ks,j,k,r,active,record,phase,sample,noChild,first,second,third,birthRequest⟩,⟨ends.stdin,ends.outputWriter,ends.statusWriter,word,
      separate _ _ _ _ ends.stdin ends.outputWriter rfl rfl,apart,ends.separate⟩,
    ⟨gone,readerO,(cut.bytes inv src readerI).trans bytes,cut.empty inv src emptyOutput,
      cut.empty inv src emptyStatus,chunk_of_push ((cut.row inv src readerI).trans queued)⟩,
    rootCwd_at_fork inv src call⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
