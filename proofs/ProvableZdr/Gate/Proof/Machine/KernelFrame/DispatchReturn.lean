import ProvableZdr.Gate.Proof.Machine.ChildExit
import ProvableZdr.Gate.Proof.Machine.ChildDescriptors
import ProvableZdr.Gate.Proof.Files.WriteActions

namespace ProvableZdr.Gate.Proof.Walk
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Without live KVM objects the post-handler driver sweep preserves the actual result kernel. -/
theorem dispatch_noKvm {R : KernelData → Prop} {k : KernelData} {nr raw answers cpu result handler}
    (free : ∀ {v}, R v → VM.NoKvm v) (catalogAt : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out, last) →
      R last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) : R result.kernel := by
  unfold Syscalls.execute at ran
  rw [catalogAt] at ran
  obtain ⟨last, wrapped, finished⟩ := Walk.runOutcome_ok ran
  rw [finished]
  unfold withDriverReleaseOnReturn at wrapped
  obtain ⟨out, mid, act, tail⟩ := run_bind_ok wrapped
  have keep := body act
  dsimp only at tail
  split at tail
  · obtain ⟨t, c1, lookup, tail⟩ := run_bind_ok tail
    rw [(run_getCurrentTask lookup).1] at tail
    obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok tail
    change Kvm.releaseUnheld _ mid = .ok (_, _) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (free keep).allKvmReferenced] at sweep
    obtain ⟨rfl, same⟩ := Prod.mk.inj (Except.ok.inj sweep)
    rw [← same] at tail
    exact (Prod.mk.inj (Except.ok.inj tail)).2 ▸ keep
  · exact (Prod.mk.inj (Except.ok.inj tail)).2 ▸ keep

/-- A returning handler that preserves a kernel predicate reaches the same predicate
after the engine's driver-release check. -/
theorem returning_noKvm {R : KernelData → Prop} {k : KernelData} {nr raw answers cpu result}
    {f : RawArguments → SysM (BitVec 64)} (old : R k) (free : ∀ {v}, R v → VM.NoKvm v)
    (which : catalog.lookup nr = some (Handler.returning f)) (body : Files.WriteActions.KernelKeeps R (f raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) : R result.kernel := by
  apply dispatch_noKvm free which _ ran
  intro last out one
  obtain ⟨_, inner, _⟩ := returning_run one
  exact body old inner

end ProvableZdr.Gate.Proof.Walk
