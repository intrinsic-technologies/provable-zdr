import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.WritePipes
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkResume

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.KfFields Sub.CatalogFrames

private theorem interrupt_pipes (file : OpenFileId) (done : Nat) :
    Quiet.Handlers.Walk.Act PipesEq (Pipe.interruptWrite file done) := by
  apply Quiet.Handlers.Walk.Act.of_from
  intro k
  unfold Pipe.interruptWrite
  repeat' hwalk

/-- A retry uses the open description held by its original write. Recording
the result and releasing that reference can only remove a different pipe. -/
theorem reporterRetry_other {s u : KernelState} {tid answers es task entry file buf n done}
    {status other : PipeId} (mi : MachineInv s) (found : s.external.task? tid = some task)
    (blocked : task.phase = .blocked entry (.pipeWrite file buf n done))
    (opened : s.external.openFiles.openFiles.get? file = some (Llama2c.pipeFile status 1))
    (reader : s.external.pipeHasReader status = true) (ne : other ≠ status)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    SinkDispatch.KeepB other s.external u.external := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨r,ran,kernel⟩ := Contracts.Sink.resume_run_result step
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨g,m,t,e,wait,_,_,afterPipes,hit,phase,trace,tables,beforePipes⟩ :=
    SinkResume.trace_pipes ready mi.sockets (facts.waits tid) ran
  cases Option.some.inj (found.symm.trans hit)
  obtain ⟨rfl,rfl⟩ := Task.Phase.blocked.inj (phase.symm.trans blocked)
  obtain @⟨op,ctx,mid,out,committed,_,chosen,start,body,record,release⟩ := trace
  have files : ctx.kernel.openFiles = s.external.openFiles := by rw [start]; exact tables.openFiles
  have pipes : ctx.kernel.pipes = s.external.pipes := by rw [start]; exact beforePipes
  have kept : SinkDispatch.KeepB other ctx.kernel mid.kernel := by
    cases chosen <;> rename_i eq <;> cases eq
    · exact SinkDispatch.KeepB.of_eq (interrupt_pipes _ _ body)
    · obtain ⟨actual,id,row,target,pass⟩ := SinkResumeRead.getPipe_bind body
      rw [files,opened] at row
      cases row
      cases target
      have live : ctx.kernel.pipeHasReader status = true := by
        simpa only [KernelData.pipeHasReader,files,KernelData.pipe?,pipes] using reader
      have same := Pid1OpenSites.Marker.writePass_others (origin := ctx.kernel) _ _ _ _ _ _
        (fun _ _ => rfl) live pass
      exact .inl (SinkRead.bytesOf_of_pipe (same other ne))
  have recorded : committed.pipes = mid.kernel.pipes := by cases record <;> rfl
  have drop := SinkRelease.releaseOpenFilesChecked release
  have final_ : SinkDispatch.KeepB other ctx.kernel m :=
    kept.then_sub (SinkWalk.SinkSub.of_sub ((SinkRelease.PipesSub.of_eq recorded).trans drop))
  rw [kernel]
  exact (SinkResume.keepB_pipes_left final_ pipes).then_eq afterPipes

end ProvableZdr.Gate.Proof.Sub.ChildExec
