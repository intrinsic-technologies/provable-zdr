import ProvableZdr.Gate.Proof.Machine.ChildResume

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace Walk
open Resume

/-- A catalog dispatch for a relation from the starting kernel that a quiet step extends: the
driver sweep after a returning handler is quiet. -/
theorem dispatch_rel {R : KernelData → Prop} {k : KernelData} {nr : BitVec 64}
    {raw answers cpu result} {handler : Handler} {post : Outcome → Prop}
    (which : catalog.lookup nr = some handler)
    (footprint : ∀ {last out},
      (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      R last.kernel ∧ post out)
    (quiet : ∀ {mid u}, R mid → Quiet mid u → R u)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    R result.kernel ∧ post result.outcome := by
  unfold Syscalls.execute at done
  rw [which] at done
  unfold runOutcome at done
  dsimp only at done
  cases eq : (withDriverReleaseOnReturn (handler raw)).run
      { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    have shape : result.kernel = ctx.kernel ∧ result.outcome = out := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first
          | cases done
          | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
      · cases done; exact ⟨rfl, rfl⟩
    rw [shape.1, shape.2]
    unfold withDriverReleaseOnReturn at eq
    obtain ⟨inner, mid, bodyRan, rest⟩ := run_bind_ok eq
    obtain ⟨held, good⟩ := footprint bodyRan
    dsimp only at rest
    split at rest
    · obtain ⟨caller, c1, got, rest1⟩ := run_bind_ok rest
      obtain ⟨same, _⟩ := run_getCurrentTask got
      subst same
      obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok rest1
      cases tail
      exact ⟨quiet held (Quiets.driver _ sweep), good⟩
    · cases rest
      exact ⟨held, good⟩

end Walk
end ProvableZdr.Gate.Proof
