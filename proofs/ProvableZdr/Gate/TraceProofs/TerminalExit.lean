import ProvableZdr.Gate.TraceProofs.RunDispatch
import LinuxUserProofs.Process.EnvironmentPipes

/-! The frozen observer across child exit, including an idle parent notification. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.TwoProcessFrame

/-- A queued SIGCHLD notification publishes exactly the already committed status.
The parent may receive the signal, or auto-reap, without touching the child's sink. -/
theorem idle_notification {p : Machine.Platform} {j u : KernelState} {tid : Tid} {answers events}
    (idle : j.external.current = none) (waiting : j.external.notifyingChild = some tid.toProcessId)
    (actual : Engine.step p j (.reply answers) = .next u events) :
    ∃ proc status, j.external.process? tid.toProcessId = some proc ∧
      proc.exitStatus = some status ∧ events = [.exit tid.toProcessId status] ∧ u.external.pipes = j.external.pipes := by
  simp only [Engine.step, idle, waiting, Option.isNone_none, Option.isSome_some, Bool.and_self, ite_true] at actual
  cases notification : j.external.notifyParent answers with
  | none => rw [notification] at actual; contradiction
  | some pair =>
    obtain ⟨next, log⟩ := pair
    rw [notification] at actual
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj actual
    obtain ⟨pid, proc, status, queued, found, recorded, emitted, kept⟩ := notify_exit notification
    cases Option.some.inj (queued.symm.trans waiting)
    exact ⟨proc, status, found, recorded, emitted, kept⟩

/-- Once the solo child has exited, an actual idle joint notification can consume
its packet without a solo decision. The observer requires the very same status. -/
theorem align_idle_notification {tid : Tid} {left right : PipeId} {j u : KernelState}
    {answers log status proc prior soloEvents jointTail soloTail}
    (idle : j.external.current = none) (waiting : j.external.notifyingChild = some tid.toProcessId)
    (actual : Engine.step P j (.reply answers) = .next u log)
    (found : j.external.process? tid.toProcessId = some proc) (committed : proc.exitStatus = some status)
    (already : Event.exit tid.toProcessId status ∈ soloEvents)
    (rest : ReplayAlignment tid left right (prior ++ log) soloEvents jointTail soloTail) :
    ReplayAlignment tid left right prior soloEvents (⟨j,.reply answers,u,log⟩ :: jointTail) soloTail := by
  obtain ⟨_,_,group,code,rfl,pipes⟩ := idle_notification idle waiting actual
  cases Option.some.inj (group.symm.trans found)
  cases Option.some.inj (code.symm.trans committed)
  apply ReplayAlignment.jointExit _ rest
  refine ⟨status,?_,already,by simp,?_⟩
  · change (do
      if j.external.current == some tid then return (← (← j.external.task? tid).exitWork).status
      guard (j.external.current.isNone && j.external.notifyingChild == some tid.toProcessId)
      let p ← j.external.process? tid.toProcessId
      p.exitStatus <|> p.groupExit <|> p.leaderExitStatus) = some status
    simp [idle,waiting,found,committed,guard]
  · simp only [Llama2c.pipeBytes,KernelData.pipe?,pipes]

end ProvableZdr.Gate.FrameProofs
