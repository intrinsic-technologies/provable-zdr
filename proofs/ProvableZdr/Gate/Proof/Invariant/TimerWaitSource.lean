import ProvableZdr.Gate.Proof.Invariant.TimerTable
import ProvableZdr.Gate.Contracts.Sink.ResumeEdge
import ProvableZdr.Gate.Contracts.Attempt.Private
import LinuxUserProofs.VM.GrowingStacks

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- An accepted resume has an actual blocked owner. The scheduler never
runs a blocked call on a task that is already current. -/
theorem resume_source {p s tid answers u events}
    (step : Engine.step p s (.resume tid answers) = .next u events) :
    ∃ task entry wait, s.external.task? tid = some task ∧ task.phase = .blocked entry wait ∧
      s.external.current ≠ some tid := by
  have has : ∃ t entry wait, s.external.task? tid = some t ∧ t.phase = .blocked entry wait := by
    apply Classical.byContradiction
    intro absent
    rw [VM.engine_resume_notBlocked tid answers (fun t found e w phase => absent ⟨t,e,w,found,phase⟩)] at step
    contradiction
  obtain ⟨task,entry,wait,found,phase⟩ := has
  refine ⟨task,entry,wait,found,phase,?_⟩
  intro selected
  let body := withDriverReleaseOnCompletion tid (resumeStep tid)
  let start : Context := ⟨s.external,answers,[],none,Engine.cpuInfo p⟩
  let stop := Stop.invariant "a blocked task is current"
  have raw : body.run {start with failedGrowths := some []} = .error stop := by
    simp [body,start,stop,withDriverReleaseOnCompletion,resumeStep,found,phase,selected,
      StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,
      Except.bind,Except.pure,throw,throwThe,MonadExceptOf.throw,StateT.lift]
  have finish := VM.growingStacks_run_error body start stop raw (fun _ _ _ _ eq => nomatch eq)
  have stopped : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo p) = .error stop := by
    change Syscalls.run start.kernel start.answers (growingStacks body) start.cpu = _
    simp only [Syscalls.run,runOutcome,StateT.run_map,show (growingStacks body).run
      ⟨start.kernel,start.answers,[],none,start.cpu⟩ = .error stop from finish]
    rfl
  have pass {c : Prop} [Decidable c] {x : Step.Result}
      (ok : (if c then .reject else x) = .next u events) : x = .next u events := by
    split at ok <;> first | contradiction | exact ok
  simp only [Engine.step,stopped,stop,Step.Result.ofStop] at step
  have bad := pass (pass (pass step))
  contradiction

/-- The owner of a successful resume was off the processor. -/
theorem resume_not_current {p s tid answers u events}
    (step : Engine.step p s (.resume tid answers) = .next u events) : s.external.current ≠ some tid := by
  obtain ⟨_,_,_,_,_,off⟩ := resume_source step
  exact off

end ProvableZdr.Gate.Proof.Timerfd
