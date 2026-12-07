import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

private theorem complete_of_no_failure {exe : Loader.Executable} {input launch choice interpreter}
    (h : LinuxUser.Loader.failure exe input launch choice interpreter = none) :
    launch.inherited.limits.isComplete = true := by
  unfold LinuxUser.Loader.failure Loader.Layout.failure at h
  split at h
  · contradiction
  · rename_i early
    unfold Loader.Layout.launchFailure at early
    have all := List.findSome?_eq_none_iff.mp early
    let failure := Loader.failsIf (!launch.inherited.limits.isComplete)
      (.unsupported "the launch does not give every resource limit")
    have no := all failure (by
      apply List.Mem.tail
      apply List.Mem.tail
      apply List.Mem.tail
      apply List.Mem.tail
      apply List.Mem.tail
      apply List.Mem.tail
      exact List.Mem.head _)
    simpa [failure, Loader.failsIf] using no

private theorem complete_of_loaded {p exe argv envp cfg boot choice s}
    (h : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    boot.limits.isComplete = true := by
  obtain ⟨_, passed⟩ := LinuxUserProofs.VM.failure_of_load
    (LinuxLemmas.loadInit_ok (LinuxLemmas.loadInit_ok_of_some h))
  exact complete_of_no_failure passed

/-- Two of the faithful launch premises follow from the frozen boot condition
alone, including for an arbitrary permitted resource-limit table. -/
theorem boot_resources {b} (ok : BootOk installed gateElf b) :
    b.limits.isComplete = true ∧ 255 < b.minor ∧ b.minor < 2^20 := by
  have minor := ok.2.1
  change Driver.validDynamicMinor b.minor = true at minor
  simp [Driver.validDynamicMinor, Driver.MISC_DYNAMIC_MINOR, DeviceNumber.valid] at minor
  obtain ⟨s, loaded⟩ := Option.isSome_iff_exists.mp ok.1
  unfold sBoot at loaded
  cases e : readExecutable gateElf with
  | error err => simp [e, Except.toOption] at loaded
  | ok exe =>
    simp only [e, Except.toOption] at loaded
    exact ⟨complete_of_loaded loaded, of_decide_eq_true minor.1, minor.2.2⟩

end ProvableZdr.Gate.Proof
