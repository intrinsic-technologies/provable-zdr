import ProvableZdr.Gate.Contracts.Launch.ForkUserFresh
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe
import LinuxUserProofs.Process.SleepFrame
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof
open LinuxUser LinuxUser.Syscalls LinuxUserProofs TwoProcessFrame Spec Spec.Gate

/-- Resuming a signalled pause consumes no answer and delivers the restart
entry only to the resumed thread. -/
theorem pause_resume_signalled {k : KernelData} {tid task entry} (answers : List Answer)
    (cpu : CpuInfo) (found : k.task? tid = some task) (blocked : task.phase = .blocked entry .pause)
    (off : k.current ≠ some tid) (signal : task.signalPending = true) (noKvm : VM.NoKvm k) :
    (resume tid).run ⟨k, answers, [], none, cpu⟩ =
      .ok (0, ⟨afterSleepInterrupt k tid task entry, answers, [], none, cpu⟩) := by
  let final := afterSleepInterrupt k tid task entry
  let last : Context := ⟨final, answers, [], some [], cpu⟩
  let done := {task with phase := Task.Phase.interrupted entry .ERESTARTNOHAND}
  have finished : final.task? tid = some done := by
    change (KernelData.setTask _ tid _).task? tid = _
    simp [task?_setTask, done]
  have restart : Errno.restartCode? Errno.ERESTARTNOHAND.result = some .ERESTARTNOHAND := by decide
  have different : Errno.ERESTARTNOHAND.result ≠ Errno.ERESTART_RESTARTBLOCK.result := by decide
  have body : resumeStep tid ⟨k, answers, [], some [], cpu⟩ = .ok (0, last) := by
    simp [resumeStep, found, blocked, off, signal, different, waitOperations,
      setKernel, getCurrentTask, getCurrent, KernelData.currentTask?, task?_setTask,
      modifyCurrentTask, modifyKernel, restart, setReleased_eq,
      KernelData.releaseOutputs_of_sockets, Wait.releaseOrder, Wait.references, List.foldlM_nil, pure,
      StateT.pure, bind, StateT.bind, get, getThe, MonadStateOf.get,
      StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Except.bind,
      Except.pure, last, final, afterSleepInterrupt, sleepCaller]
  have safe : VM.NoKvm final := ⟨noKvm.files, noKvm.vms⟩
  have release := VM.releaseUnheld_run_of_allKvmReferenced task.space last safe.allKvmReferenced
  have wrapped : (withDriverReleaseOnCompletion tid (resumeStep tid)).run
      ⟨k, answers, [], some [], cpu⟩ = .ok (0,last) := by
    simp [withDriverReleaseOnCompletion, found, body, show last.kernel = final from rfl, finished,
      Driver.releaseUnheld, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
      StateT.get, pure, Except.bind, Except.pure, done, release, StateT.pure]
  exact VM.growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ last 0 wrapped

end ProvableZdr.Gate.Proof
