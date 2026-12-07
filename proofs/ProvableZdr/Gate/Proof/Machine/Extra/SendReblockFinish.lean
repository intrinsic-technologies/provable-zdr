import ProvableZdr.Gate.Proof.Machine.Extra.TransferReturn
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- After a partial send the new blocked iterator holds the original reference.
Restoring the previous CPU selection therefore releases no file. -/
theorem send_reblock_finish {c mid : Context} {t entry it next} (row : c.kernel.task? pid1 = some t)
    (blocked : t.phase = .blocked entry (.socket (.vsock (.send it))))
    (off : c.kernel.current ≠ some pid1) (normal : c.answers.head? ≠ some Answer.interrupt)
    (quiet : t.signalPending = false) (free : VM.NoKvm mid.kernel)
    (on : mid.kernel.current = some pid1)
    (seen : mid.kernel.task? pid1 = some {t with phase := .blocked entry (.socket (.vsock (.send next)))})
    (file : next.file = it.file)
    (action : (Socket.Vsock.resumeTransfer it true false).run (transferCaller c t entry) = .ok (.blocked,mid)) :
    ∃ last, (resumeStep pid1).run c = .ok (0,last) ∧ VM.NoKvm last.kernel := by
  let calling := {c.kernel with current := some pid1}.setTask pid1 {t with phase := .syscall entry}
  let after := {mid.kernel with current := c.kernel.current}
  let wait := Wait.socket (.vsock (.send it))
  have atMid : mid.kernel.currentTask? = some {t with phase := .blocked entry (.socket (.vsock (.send next)))} := by
    simp [KernelData.currentTask?,on,seen]
  have released : (wait.releaseOrder after.openFileHeld).foldlM
      (fun current file => current.releaseOpenFileChecked file) after = .ok after := by
    rw [releaseOrder_of_reblocked (old := wait) (by trivial)
      (show after.task? pid1 = _ from seen) rfl (show some it.file = some next.file from congrArg some file.symm)]
    rfl
  have ops : waitOperations pid1 t entry (.socket (.vsock (.send it))) =
      ⟨.asCurrent (Socket.Vsock.resumeTransfer it true false),some (Socket.Vsock.resumeTransfer it true true),true⟩ := rfl
  change (Socket.Vsock.resumeTransfer it true false) ⟨calling,c.answers,c.events,c.failedGrowths,c.cpu⟩ = .ok (.blocked,mid) at action
  refine ⟨{mid with kernel := after},?_,⟨free.files,free.vms⟩⟩
  simp [resumeStep,row,blocked,off,ops,normal,setKernel,setReleased_eq,getCurrentTask,
    readIfNext,peekAnswer?,discard,Functor.mapConst,Function.comp_apply,
    quiet,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
    StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,liftM,MonadLiftT.monadLift,
    MonadLift.monadLift,StateT.lift,show ({c.kernel with current := some pid1}.setTask pid1 {t with phase := .syscall entry}) = calling from rfl,
    action,atMid]
  erw [released]
  have none : KernelData.releaseOutputs mid.kernel after = [] := KernelData.releaseOutputs_of_sockets rfl
  first
    | (simp only [StateT.bind, StateT.modifyGet, StateT.pure, bind, Except.bind, pure, Except.pure, none,
        List.append_nil]; done)
    | (simp only [StateT.bind, StateT.modifyGet, StateT.pure, none, List.append_nil]; rfl)
    | simp [StateT.bind, StateT.modifyGet, StateT.pure, none]

end ProvableZdr.Gate.Proof.Extra.KernelStop
