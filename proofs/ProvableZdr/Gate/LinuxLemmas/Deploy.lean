import ProvableZdr.Gate.LinuxLemmas.LoadInit
import ProvableZdr.Spec.Llama2c.Statements

/-! # `CpuUnlimited` from the boot (lean-x86)

`DeployLaunchOk` now asks for `CpuUnlimited lim`: PID 1's `RLIMIT_CPU` soft limit is
`RLIM_INFINITY`. The gate's `BootOk` does not constrain `b.limits`, but it does not need to. On
lean-x86 `Loader.load` refuses a launch whose inherited `RLIMIT_CPU` soft limit is finite
(`inheritedFailure`, `cpuLimitGap`), and `sBoot` hands `b.limits` to `loadInit`, which is `load`
with those limits (`LinuxLemmas.loadInit_ok`). So a boot that `sBoot` accepts has an unlimited CPU limit:
`cpuUnlimited_of_sBoot`, and `bootOk_cpuUnlimited` for `BootOk`. -/

namespace ProvableZdr.Gate.LinuxLemmas
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- A launch the loader covers inherits no finite `RLIMIT_CPU` soft limit. -/
theorem cpuUnlimited_of_inheritedFailure {inherited : Loader.Inherited}
    (ok : Loader.inheritedFailure inherited = none) : Spec.Llama2c.CpuUnlimited inherited.limits := by
  unfold Loader.inheritedFailure at ok
  rw [List.findSome?_eq_none_iff] at ok
  have cpu := ok _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  intro l found
  have finite : ((inherited.limits.limit RLIMIT_CPU).toOption.any (·.soft != RLIM_INFINITY)) = false := by
    cases hc : (inherited.limits.limit RLIMIT_CPU).toOption.any (·.soft != RLIM_INFINITY)
    · rfl
    · simp [Loader.failsIf, hc] at cpu
  have unfolded : (inherited.limits.limit RLIMIT_CPU).toOption = some l := found
  rw [unfolded] at finite
  simpa using finite

/-- `launchFailure`'s checks include `inheritedFailure`. -/
theorem inheritedFailure_of_launchFailure {l : Loader.Layout} {exe : Loader.Executable}
    {input : Loader.Input} {launch : Loader.Launch}
    (ok : l.launchFailure exe input launch = none) : Loader.inheritedFailure launch.inherited = none := by
  unfold Loader.Layout.launchFailure at ok
  dsimp only at ok
  rw [List.findSome?_eq_none_iff] at ok
  exact ok _ (.tail _ (.tail _ (.head _)))

/-- A successful `load` passed `launchFailure`. -/
theorem launchFailure_of_load {p : Machine.Platform} {exe : Loader.Executable} {input : Loader.Input}
    {launch : Loader.Launch} {choice : Loader.Choice} {tid : Tid} {s : KernelState}
    (ok : Loader.load p exe input launch choice tid = .ok s) :
    (Loader.layout exe input launch choice).launchFailure exe input launch = none := by
  unfold Loader.load at ok
  by_cases bad : tid.val = 0 ∨ tid.val ≥ pidMaxLimit
  · rw [if_pos bad] at ok
    exact nomatch ok
  · rw [if_neg bad] at ok
    cases h : (Loader.layout exe input launch choice).launchFailure exe input launch with
    | none => rfl
    | some reason =>
      simp only [h] at ok
      exact nomatch ok

/-- A successful `load` inherits an unlimited `RLIMIT_CPU`. -/
theorem cpuUnlimited_of_load {p : Machine.Platform} {exe : Loader.Executable} {input : Loader.Input}
    {launch : Loader.Launch} {choice : Loader.Choice} {tid : Tid} {s : KernelState}
    (ok : Loader.load p exe input launch choice tid = .ok s) :
    Spec.Llama2c.CpuUnlimited launch.inherited.limits :=
  cpuUnlimited_of_inheritedFailure (inheritedFailure_of_launchFailure (launchFailure_of_load ok))

/-- A boot that the installed loader accepts has an unlimited `RLIMIT_CPU` soft limit. -/
theorem cpuUnlimited_of_sBoot {model : Model} {gate : Prelude.Bytes.Chunked} {b : BootInput}
    {s : KernelState} (installed : installedModel = some model) (loaded : sBoot model gate b = some s) :
    Spec.Llama2c.CpuUnlimited b.limits := by
  obtain rfl := Option.some.inj (installed.symm.trans Proof.installed_eq)
  unfold sBoot at loaded
  cases read : (readExecutable gate).toOption with
  | none => simp [read] at loaded
  | some image =>
    simp only [read, Option.bind_eq_bind, Option.bind_some] at loaded
    exact cpuUnlimited_of_load (loadInit_ok (loadInit_ok_of_some loaded))

/-- `BootOk` implies `CpuUnlimited b.limits`: `sBoot` succeeded, so `load` did not refuse
the boot's limits. -/
theorem bootOk_cpuUnlimited {model : Model} {gate : Prelude.Bytes.Chunked} {b : BootInput}
    (installed : installedModel = some model) (ok : BootOk model gate b) :
    Spec.Llama2c.CpuUnlimited b.limits := by
  obtain ⟨loaded, _⟩ := ok
  obtain ⟨s, found⟩ := Option.isSome_iff_exists.mp loaded
  exact cpuUnlimited_of_sBoot installed found

/-- `bootOk_cpuUnlimited` for the installed model. -/
theorem bootOk_installed_cpuUnlimited {gate : Prelude.Bytes.Chunked} {b : BootInput}
    (ok : BootOk Proof.installed gate b) : Spec.Llama2c.CpuUnlimited b.limits :=
  bootOk_cpuUnlimited Proof.installed_eq ok

end ProvableZdr.Gate.LinuxLemmas
