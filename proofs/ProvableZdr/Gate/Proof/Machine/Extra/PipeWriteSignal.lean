import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteFinish
import ProvableZdr.Gate.Proof.Machine.ProcessExitCommit

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Preparing a self-directed SIGPIPE may consume the signal allocation answer.
The task and its process are available throughout preparation. -/
theorem pipe_signal_prepare {k : KernelData} {tid task proc}
    (row : k.currentTask? = some task) (atProc : k.currentProcess? = some proc) :
    ReadStep k (SendSignal.prepare tid task Signal.SIGPIPE Signal.SI_USER) := by
  have state : ReadStep k (get : SysM Context) := fun _ same growth => ⟨same,growth,Nat.le_refl _⟩
  have current : ReadStep k getCurrentTask := by
    intro c same growth
    have step : getCurrentTask.run c = .ok (task,c) := by simp [getCurrentTask,StateT.run_bind,same,row]; rfl
    rw [step]; exact ⟨same,growth,Nat.le_refl _⟩
  have process : ReadStep k getProcess := by
    intro c same growth
    have step : getProcess.run c = .ok (proc,c) := by simp [getProcess,StateT.run_bind,same,atProc]; rfl
    rw [step]; exact ⟨same,growth,Nat.le_refl _⟩
  have drop (pid) : SendSignal.discardInitStop pid Signal.SIGPIPE = pure false := rfl
  have ignore (kernel pid blocked act) : ReadStep k (SendSignal.ignored kernel pid blocked act Signal.SIGPIPE) := by
    unfold SendSignal.ignored
    simp only [show (Signal.SIGPIPE == Signal.SIGKILL) = false by decide,Bool.and_false,Bool.false_eq_true,ite_false]
    repeat' first | apply ReadStep.of_pure | split
  have action (p) : SendSignal.action p Signal.SIGPIPE = pure (p.action Signal.SIGPIPE) := rfl
  -- lean-x86: a queued signal reads its allocation as a `QueueAllocation` answer.
  have allocation : ReadStep k SendSignal.QueueAllocation.read := by
    unfold SendSignal.QueueAllocation.read
    exact ReadStep.of_bind (ReadStep.successOr k _) (fun _ => ReadStep.of_pure k _)
  have info (sender id group user) : ReadStep k (SendSignal.queueEntry sender id group user Signal.SIGPIPE Signal.SI_USER) := by
    unfold SendSignal.queueEntry
    repeat' (try dsimp only) <;> first
      | with_reducible apply ReadStep.of_pure
      | with_reducible apply ReadStep.successOr
      | with_reducible exact allocation
      | with_reducible exact state
      | with_reducible refine ReadStep.of_bind ?_ (fun _ => ?_)
      | split
  unfold SendSignal.prepare
  simp only [drop,action]
  repeat' (try dsimp only) <;> first
    | with_reducible apply ReadStep.of_pure
    | with_reducible apply ignore
    | with_reducible apply info
    | with_reducible exact current
    | with_reducible exact process
    | with_reducible exact state
    | with_reducible refine ReadStep.of_bind ?_ (fun _ => ?_)
    | split

end ProvableZdr.Gate.Proof.Extra.KernelStop
