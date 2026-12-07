import ProvableZdr.Gate.Proof.Sub.PreExec.WriteFinish
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra.KernelStop ChildExecPath

/-- A fatal SIGPIPE leaves the reporter outside the pre-exec execution walk. -/
theorem fatal_write {c mid : Context} {tid t entry wait file bs n done}
    (found : c.kernel.task? tid = some t) (blocked : t.phase = .blocked entry wait)
    (off : c.kernel.current ≠ some tid) (normal : c.answers.head? ≠ some Answer.interrupt)
    (kind : PipeWriter file wait bs n done)
    (ran : (Pipe.resumeWrite file bs n done).run {c with kernel := pipeRetryCaller c.kernel tid t entry} = .ok (.exits,mid))
    (files : PipeFiles file mid.kernel) (exitRow : (mid.kernel.task? tid).any (·.exitWork.isNone) = false) :
    WriteAttempt c.kernel tid entry c := by
  let selected := c.kernel.current.filter fun old => (mid.kernel.task? old).any (·.exitWork.isNone)
  let after := {mid.kernel with current := selected}
  have order : wait.releaseOrder after.openFileHeld = [file].filter (fun id => !after.openFileHeld id) := by cases kind <;> rfl
  obtain ⟨released,events,release,clean⟩ := (files.tables (u := after) rfl rfl).release order
  obtain ⟨fold,-⟩ := KernelData.releaseOpenFilesChecked_ok release
  let last :=
    {mid with kernel := released, events := mid.events ++ KernelData.releaseOutputs mid.kernel released}
  have before : WriteResult c.kernel tid entry after := .inl exitRow
  apply accepted_write (last := last) (value := 0) found ?_ clean
    (before.release (files.tables rfl rfl) order release)
  change Pipe.resumeWrite file bs n done ⟨pipeRetryCaller c.kernel tid t entry,c.answers,c.events,c.failedGrowths,c.cpu⟩ =
    .ok (.exits,mid) at ran
  cases kind <;>
    simp [resumeStep,found,blocked,off,normal,waitOperations,readIfNext,peekAnswer?,setKernel,setReleased_eq,
      get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
      StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,liftM,MonadLiftT.monadLift,MonadLift.monadLift,
      StateT.lift,show ({c.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) =
        pipeRetryCaller c.kernel tid t entry from rfl,ran,exitRow,last] <;> erw [fold] <;> rfl

end ProvableZdr.Gate.Proof.Sub.PreExec
