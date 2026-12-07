import ProvableZdr.Gate.Proof.Machine.Extra.PipeRetryFinish

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A pipe writer killed by SIGPIPE leaves an exit row. The resume restores
the previous live task, releases the writer's reference, and can run the driver sweep. -/
theorem pipe_exit_finish {c mid : Context} {tid t entry wait file bs n done}
    (found : c.kernel.task? tid = some t) (blocked : t.phase = .blocked entry wait)
    (off : c.kernel.current ≠ some tid) (normal : c.answers.head? ≠ some Answer.interrupt)
    (kind : PipeWriter file wait bs n done)
    (ran : (Pipe.resumeWrite file bs n done).run {c with kernel := pipeRetryCaller c.kernel tid t entry} = .ok (.exits,mid))
    (files : PipeFiles file mid.kernel) (exitRow : (mid.kernel.task? tid).any (·.exitWork.isNone) = false) :
    ∃ last, (resumeStep tid).run c = .ok (0,last) ∧ VM.NoKvm last.kernel := by
  let selected := c.kernel.current.filter fun old => (mid.kernel.task? old).any (·.exitWork.isNone)
  let after := {mid.kernel with current := selected}
  have order : wait.releaseOrder after.openFileHeld = [file].filter (fun id => !after.openFileHeld id) := by cases kind <;> rfl
  obtain ⟨released,events,release,clean⟩ := (files.tables (u := after) rfl rfl).release order
  obtain ⟨fold,rfl⟩ := KernelData.releaseOpenFilesChecked_ok release
  let last := {mid with kernel := released,events := mid.events ++ KernelData.releaseOutputs after released}
  refine ⟨last,?_,clean⟩
  change Pipe.resumeWrite file bs n done ⟨pipeRetryCaller c.kernel tid t entry,c.answers,c.events,c.failedGrowths,c.cpu⟩ =
    .ok (.exits,mid) at ran
  cases kind <;>
    simp [resumeStep,found,blocked,off,normal,waitOperations,setKernel,setReleased_eq,
      readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,
      get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
      StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,liftM,MonadLiftT.monadLift,MonadLift.monadLift,
      StateT.lift,show ({c.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) =
        pipeRetryCaller c.kernel tid t entry from rfl,ran,exitRow,last] <;> erw [fold] <;> rfl

end ProvableZdr.Gate.Proof.Extra.KernelStop
