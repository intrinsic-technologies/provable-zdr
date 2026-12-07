import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteFinish
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteSource
import ProvableZdr.Gate.Contracts.Wire.SendRetryShutdown

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- PID 1 ignores SIGPIPE on a closed pipe, both before and after stack growth
in a retry. The wakeups keep the original open description available. -/
theorem pipe_write_broken_pid1 {s : KernelState} {k t entry file id opened pipe bs count written}
    (mi : MachineInv s) (found : s.external.task? pid1 = some t) (grown : KernelFrame.Grows s.external k)
    (c : Context)
    (ctx : c.kernel = pipeRetryCaller k pid1 t entry)
    (files : PipeFiles file c.kernel) (fileRow : c.kernel.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .pipe id) (live : c.kernel.pipe? id = some pipe)
    (closed : c.kernel.pipeHasReader id = false) (bound : written ≤ Files.maxRwCount) :
    ∃ out last, (Pipe.resumeWrite file bs count written).run c = .ok (out,last) ∧
      PipeReadDone file pid1 {t with phase := .syscall entry} entry out last.kernel := by
  let caller := {t with phase := Task.Phase.syscall entry}
  have selected : c.kernel.current = some pid1 := by rw [ctx]; rfl
  have row : c.kernel.task? pid1 = some caller := by rw [ctx]; simp [pipeRetryCaller,task?_setTask,caller]
  have cur : c.kernel.currentTask? = some caller := by simp [KernelData.currentTask?,selected,row]
  have groups (id) : c.kernel.process? id = s.external.process? id := by
    rw [ctx]; change k.process? id = _; simp only [KernelData.process?,grown.quiet.processes]
  obtain ⟨pt,seen,pid,_,filters⟩ := mi.pid1.pid1Process.task
  cases Option.some.inj (found.symm.trans seen)
  obtain ⟨p,group,ending,status,init⟩ := mi.pid1.pid1Process.group
  have reaper : k.namespaceReaper = s.external.namespaceReaper := grown.induct_state
    (A := fun u => u.namespaceReaper = s.external.namespaceReaper) rfl
    (by intro v i a len r _ old; unfold StackGrowth.grow; split <;> exact old)
  have facts : Pid1ProcessFacts c.kernel := by
    refine ⟨?_,?_,⟨caller,row,pid,rfl,filters⟩,⟨p,(groups _).trans group,ending,status,init⟩⟩
    · rw [ctx]; change k.hostFacts.nestedPidNamespace = _; rw [grown.quiet.host]; exact mi.pid1.pid1Process.rootNamespace
    · rw [ctx]; exact reaper.trans mi.pid1.pid1Process.reaper
  have quiet : Cleanup.Pid1SignalsQuiet c.kernel := by
    refine ⟨?_,fun p atP => mi.pid1.pid1Quiet.group _ ((groups _).symm.trans atP)⟩
    intro task atTid
    cases Option.some.inj (row.symm.trans atTid)
    exact mi.pid1.pid1Quiet.task t found
  have dropped := Contracts.Wire.pid1_drops_sigpipe (ctx := c) selected row facts quiet
    (fun id proc atP => mi.defaultActions id proc ((groups id).symm.trans atP))
  obtain ⟨out,last,ret,done_⟩ := pipe_write_broken_return (c := c) (entry := entry) id written files selected cur bound
  refine ⟨out,last,?_,done_⟩
  rw [pipe_closed_run fileRow target live closed selected cur,StateT.run_bind,dropped,Contracts.Wire.ok_bind]
  exact ret

end ProvableZdr.Gate.Proof.Extra.KernelStop
