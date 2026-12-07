import ProvableZdr.Gate.Proof.Sub.PreExec.WriteAttempt

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Extra Extra.ChildTrack ChildExecPath

theorem marker_retry_packet : MarkerRetryPacket := by
  intro h s u tid p answers es t e file src other gate hit marker blocked step
  obtain ⟨result,raw,rfl⟩ := Resume.resume_cases step
  obtain ⟨v,last,ran,installed⟩ := Resume.run_value raw
  let root : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  let op := withDriverReleaseOnCompletion tid (resumeStep tid)
  change (growingStacks op).run root = .ok (v,last) at ran
  have attempt := marker_attempt src other gate hit marker blocked answers
  change WriteAttempt s.external tid e {root with failedGrowths := some []} at attempt
  unfold WriteAttempt at attempt
  cases act : op.run {root with failedGrowths := some []} with
  | error why =>
    change op.run {root with failedGrowths := some []} = _ at act
    rw [show withDriverReleaseOnCompletion tid (resumeStep tid) = op from rfl,act] at attempt
    rw [VM.growingStacks_run_error op root why act attempt] at ran
    contradiction
  | ok pair =>
    obtain ⟨val,finished⟩ := pair
    rw [show withDriverReleaseOnCompletion tid (resumeStep tid) = op from rfl,act] at attempt
    rw [VM.growingStacks_run_ok op root finished val act] at ran
    cases ran
    have end_ : result.kernel = finished.kernel := installed
    change Outside {s with external := result.kernel} tid ∨ SameMemory s.external result.kernel ∧ _
    rw [end_]
    rcases attempt with dead | ok
    · left
      intro b row
      right
      rw [row] at dead
      cases phase : b.phase <;> simp [Task.exitWork,phase] at dead
      exact ⟨_,rfl⟩
    exact .inr ok

/-- Every run of a selected pre-exec gate child takes an accepted machine edge. -/
theorem runs {h s w tid i} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (owner : KernelData.UserExecution s.external tid)
    (gate : childExecutable s tid ≠ some 4) : PathState.Runs s i :=
  runs_of_write_retry inv src other owner gate (write_retry_of_packet marker_retry_packet)

end ProvableZdr.Gate.Proof.Sub.PreExec
