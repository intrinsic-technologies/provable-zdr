import LinuxUser.Syscalls.Monad

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUser.Syscalls

/-- Invert every successful execution of the kernel's growingStacks wrapper.
A retry removes its growth answer and starts again from the grown pre-state.
The final result uses the actual last execution of the body. -/
theorem growing_stacks_post {α : Type} (action : SysM α) (B : KernelData → Prop) (R : α → KernelData → Prop)
    (body : ∀ source value next, B source.kernel → action.run source = .ok (value, next) → R value next.kernel)
    (growth : ∀ k id start count permissions kind, B k → B (StackGrowth.grow k id start count permissions kind))
    {ctx next : Context} {value : α} (before : B ctx.kernel)
    (accepted : (growingStacks action).run ctx = .ok (value, next)) : R value next.kernel := by
  unfold growingStacks at accepted
  dsimp only [StateT.run] at accepted
  generalize fuelEq : ctx.answers.length + 1 = fuel at accepted
  generalize stateEq : ctx.kernel = state at accepted
  generalize answersEq : ctx.answers = answers at accepted
  rw [stateEq] at before
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at accepted => lhs; whnf
    split at accepted
    · dsimp only at accepted
      split at accepted
      · exact ih _ (growth _ _ _ _ _ _ before) _ accepted
      · contradiction
    · rename_i answer mid ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj accepted)
      exact body _ _ mid before ran
    · contradiction

theorem growing_stacks_preserves {α : Type} (action : SysM α) (B R : KernelData → Prop)
    (body : ∀ source value next, B source.kernel → action.run source = .ok (value, next) → R next.kernel)
    (growth : ∀ k id start count permissions kind, B k → B (StackGrowth.grow k id start count permissions kind))
    {ctx next : Context} {value : α} (before : B ctx.kernel)
    (accepted : (growingStacks action).run ctx = .ok (value, next)) : R next.kernel :=
  growing_stacks_post action B (fun _ => R) body growth before accepted

end ProvableZdr.Gate.Contracts.Sink
