import ProvableZdr.Gate.Proof.Sub.ChildFit.Stages

/-!
# The catalog's return wrapper

`Syscalls.execute` runs a catalog handler under `withDriverReleaseOnReturn`: after a returning
handler, the driver sweep (`Driver.releaseUnheld`) releases the KVM objects nothing references. With
no KVM object (`VM.NoKvm`, part of `Fit`) the sweep reads no answer and leaves the kernel as it was.

* `dispatch_calm : DispatchCalm`.
* `execute_quiet`: a catalog handler that keeps `Keeps` and appends only silent events from a
  kernel without KVM objects gives a result with no socket output and the NSM log kept.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildFit
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

variable {T : FileTableId}

/-- The driver sweep without KVM objects keeps the kernel and the events. -/
theorem sweep_run {ctx last : Context} {space : AddressSpaceId} {v : Unit}
    (clean : VM.NoKvm ctx.kernel) (ran : (Driver.releaseUnheld space).run ctx = .ok (v, last)) :
    last.kernel = ctx.kernel ∧ last.events = ctx.events := by
  have referenced := clean.allKvmReferenced
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨failed, mid, loop, rest⟩ := run_bind_ok ran
  rw [VM.releaseKvmFiles_eq_self_of_allKvmReferenced _ referenced,
    VM.kvmApicTeardowns_eq_nil_of_allKvmReferenced _ _ referenced] at loop
  simp only [List.forIn_nil] at loop
  cases loop
  cases rest
  exact ⟨by dsimp only; exact VM.releaseKvm_eq_self_of_allKvmReferenced _ _ _ referenced, rfl⟩

/-- A run of the wrapper: the body's run, then a sweep that keeps the kernel and the events when
there is no KVM object. -/
theorem dispatch_run {body : SysM Outcome} {ctx last : Context} {v : Outcome}
    (ran : (withDriverReleaseOnReturn body).run ctx = .ok (v, last)) :
    ∃ mid, body.run ctx = .ok (v, mid) ∧
      (VM.NoKvm mid.kernel → last.kernel = mid.kernel ∧ last.events = mid.events) := by
  unfold withDriverReleaseOnReturn at ran
  obtain ⟨out, mid, bodyRan, rest⟩ := run_bind_ok ran
  dsimp only at rest
  split at rest
  · obtain ⟨task, c1, got, rest1⟩ := run_bind_ok rest
    obtain ⟨same, _⟩ := run_getCurrentTask got
    subst same
    obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok rest1
    cases tail
    exact ⟨c1, bodyRan, fun clean => sweep_run clean sweep⟩
  · cases rest
    exact ⟨last, bodyRan, fun _ => ⟨rfl, rfl⟩⟩

/-- Piece `DispatchCalm`: the catalog's return wrapper keeps `Calm`. -/
theorem dispatch_calm : DispatchCalm := by
  intro T body calm ctx v last fit ran
  obtain ⟨mid, bodyRan, sweep⟩ := dispatch_run ran
  obtain ⟨g, k, e⟩ := calm fit bodyRan
  obtain ⟨kernel, events⟩ := sweep g.clean
  rw [kernel]
  exact ⟨g, k, e.trans (.of_eq events)⟩

/-- A catalog handler that, from kernel `k` without KVM objects, keeps `Keeps` and appends only
silent events: no socket output, and the NSM log kept. -/
theorem execute_quiet {k : KernelData} {nr : BitVec 64} {raw : RawArguments}
    {answers : List Answer} {cpu : CpuInfo} {r : Result} {handler : Handler}
    (which : catalog.lookup nr = some handler) (clean : VM.NoKvm k)
    (frame : ∀ {w : Outcome} {mid : Context},
      (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (w, mid) →
      Keeps T k mid.kernel ∧ Emits { kernel := k, answers := answers, cpu := cpu } mid)
    (done : Syscalls.execute k nr raw answers cpu = .ok r) :
    r.events.filterMap installed.vsock.output = [] ∧ r.kernel.drivers.nsmRequests = k.drivers.nsmRequests := by
  unfold Syscalls.execute at done
  rw [which] at done
  dsimp only at done
  refine quiet_of (fun ran => ?_) done
  obtain ⟨mid, bodyRan, sweep⟩ := dispatch_run ran
  obtain ⟨keeps, emits⟩ := frame bodyRan
  obtain ⟨kernel, events⟩ := sweep (keeps.noKvm clean)
  exact ⟨by rw [kernel]; exact keeps.nsm, emits.trans (.of_eq events)⟩

/-- A catalog handler that is `Calm` gives, from a `Fit` kernel, a result with no socket output and
the NSM log kept. -/
theorem execute_calm {k : KernelData} {nr : BitVec 64} {raw : RawArguments}
    {answers : List Answer} {cpu : CpuInfo} {r : Result} {handler : Handler}
    (which : catalog.lookup nr = some handler) (fit : Fit T k) (calm : Calm T (handler raw))
    (done : Syscalls.execute k nr raw answers cpu = .ok r) :
    r.events.filterMap installed.vsock.output = [] ∧ r.kernel.drivers.nsmRequests = k.drivers.nsmRequests :=
  execute_quiet which fit.clean (fun ran => let ⟨_, keeps, emits⟩ := calm fit ran; ⟨keeps, emits⟩)
    done

end ProvableZdr.Gate.Proof.Sub.ChildFit
