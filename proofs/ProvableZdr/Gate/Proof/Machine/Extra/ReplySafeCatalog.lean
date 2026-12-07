import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCases
import LinuxUserProofs.VM.KvmRelease

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open LinuxUser LinuxUserProofs Syscalls

/-- Rejection comes from the selected handler or its trailing answers when a
return leaves a current task and all KVM objects referenced. -/
theorem catalogStopped {k : KernelData} {nr raw answers cpu why} {handler : Handler}
    (which : catalog.lookup nr = some handler)
    (bodyStop : ∀ err, (handler raw).run ⟨k, answers, [], none, cpu⟩ = .error err → Boot.QuietStop err)
    (returned : ∀ v last, (handler raw).run ⟨k, answers, [], none, cpu⟩ = .ok (.returns v, last) →
      VM.NoKvm last.kernel ∧ last.kernel.currentTask?.isSome = true)
    (ran : execute k nr raw answers cpu = .error why) : Boot.QuietStop why := by
  let c : Context := ⟨k, answers, [], none, cpu⟩
  simp only [execute, which, runOutcome] at ran
  change ((withDriverReleaseOnReturn (handler raw)).run c >>= _) = _ at ran
  cases h : (handler raw).run c with
  | error err =>
    have wrapped : (withDriverReleaseOnReturn (handler raw)).run c = .error err := by
      simp only [withDriverReleaseOnReturn, StateT.run_bind, h]
      rfl
    rw [wrapped] at ran
    cases ran
    exact bodyStop _ h
  | ok pair =>
    obtain ⟨out, last⟩ := pair
    have wrapped : (withDriverReleaseOnReturn (handler raw)).run c = .ok (out,last) := by
      cases out with
      | returns v =>
        obtain ⟨clean, current⟩ := returned _ _ h
        exact VM.withDriverReleaseOnReturn_run_returns _ _ _ _ h clean.allKvmReferenced current
      | _ => simp only [withDriverReleaseOnReturn, StateT.run_bind, h] <;> rfl
    rw [wrapped] at ran
    dsimp only [bind, Except.bind] at ran
    split at ran <;> cases ran
    exact .input _

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
