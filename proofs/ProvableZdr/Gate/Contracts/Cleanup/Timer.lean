import LinuxUser.Syscalls.Time.Nanosleep
import LinuxUser.Syscalls.Pause

namespace ProvableZdr.Gate.Proof.Cleanup
open LinuxUser LinuxUser.Syscalls

/-- Outcomes of successful executions of the pinned syscall body, including
the two outcomes (`returns` and `blocked`) that the engine settles differently. -/
private def Yields {α : Type} (act : SysM α) (post : α → Prop) : Prop :=
  ∀ s x t, act s = .ok (x,t) → post x

private theorem yields_bind {α β : Type} {act : SysM α} {cont : α → SysM β} {post : β → Prop}
    (h : ∀ x, Yields (cont x) post) : Yields (act >>= cont) post := by
  intro s x t eq
  cases run : act s with
  | error err => simp [bind, StateT.bind, run, Except.bind] at eq
  | ok pair =>
    obtain ⟨v,u⟩ := pair
    exact h v u x t (by simpa [bind, StateT.bind, run, Except.bind] using eq)

private theorem yields_pure {α : Type} {v : α} {post : α → Prop} (h : post v) :
    Yields (pure v) post := by
  intro s x t eq
  change Except.ok (ε := Stop) (v,s) = .ok (x,t) at eq
  cases eq
  exact h

private theorem block_yields (w : Wait) : Yields (block w) (· = .blocked) := by
  unfold block
  apply yields_bind
  intro _
  apply yields_bind
  intro _
  exact yields_pure rfl

/-- Entry of either clock_nanosleep can return just EFAULT or EINVAL or block.
This list covers all clock and memory-copy answers. -/
theorem nanosleep_entry_outcomes (args : Time.Nanosleep.Arguments) {s out t}
    (ran : Time.Nanosleep.execute args s = .ok (out,t)) :
    out = .returns Errno.EFAULT.result ∨ out = .returns Errno.EINVAL.result ∨ out = .blocked := by
  suffices h : Yields (Time.Nanosleep.execute args) (fun x =>
      x = .returns Errno.EFAULT.result ∨ x = .returns Errno.EINVAL.result ∨ x = .blocked) by
    exact h s out t ran
  unfold Time.Nanosleep.execute
  apply yields_bind
  intro clock
  cases clock with
  | none => exact yields_pure (.inr (.inl rfl))
  | some clock =>
    apply yields_bind
    intro stamp
    cases stamp with
    | none => exact yields_pure (.inl rfl)
    | some stamp =>
      dsimp only
      split
      · exact yields_pure (.inr (.inl rfl))
      · apply yields_bind
        intro _
        split
        · exact fun _ _ _ run => .inr (.inr (block_yields _ _ _ _ run))
        · apply yields_bind
          intro _
          apply yields_bind
          intro _
          exact fun _ _ _ run => .inr (.inr (block_yields _ _ _ _ run))

end ProvableZdr.Gate.Proof.Cleanup
