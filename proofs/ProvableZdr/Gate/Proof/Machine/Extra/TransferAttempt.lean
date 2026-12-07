import ProvableZdr.Gate.Proof.Machine.Extra.ReadCopy
import ProvableZdr.Gate.Proof.Machine.Extra.RetryStop

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Lift the per-attempt copy bound and input classification through stack growth
and the final check for unconsumed answers of a raw resume. -/
theorem resume_stop_of_attempts {k tid answers why}
    (attempt : ∀ u packet stop, KernelFrame.Grows k u →
      let c : Context := ⟨u,packet,[],some [],Engine.cpuInfo P⟩
      (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .error stop → ReadStop u c stop)
    (raw : Syscalls.run k answers (resume tid) (Engine.cpuInfo P) = .error why) : Boot.QuietStop why := by
  let ctx : Context := ⟨k,answers,[],none,Engine.cpuInfo P⟩
  let body := withDriverReleaseOnCompletion tid (resumeStep tid)
  change runOutcome k answers (Outcome.returns <$> growingStacks body) (Engine.cpuInfo P) = _ at raw
  simp only [runOutcome,StateT.run_map] at raw
  cases result : (growingStacks body).run ctx with
  | error stopped =>
    change (growingStacks body).run ⟨k,answers,[],none,Engine.cpuInfo P⟩ = _ at result
    rw [result] at raw
    cases raw
    exact retry_stop (ctx := ctx) (fun k packet why grown err => (attempt k packet why grown err).quiet)
      (fun k packet sid start n left grown err => by
        have stopped := attempt k packet _ grown err
        exact ⟨stopped.packet _ _ _ _ rfl,stopped.upper _ _ _ _ rfl⟩) result
  | ok pair =>
    obtain ⟨_,last⟩ := pair
    change (growingStacks body).run ⟨k,answers,[],none,Engine.cpuInfo P⟩ = _ at result
    rw [result] at raw
    dsimp only [bind,Except.bind,Functor.map,Except.map] at raw
    split at raw <;> cases raw
    exact .input _

end ProvableZdr.Gate.Proof.Extra.KernelStop
