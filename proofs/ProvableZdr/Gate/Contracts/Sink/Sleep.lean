import LinuxUser.Syscalls.Time.Nanosleep

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUser.Syscalls

/-- A timer completion may advance time and consume answers, while retaining all
pipe queues and open descriptions. -/
private def Framed {α : Type} (action : SysM α) := ∀ ctx value last,
  action.run ctx = .ok (value, last) →
  ∃ time, last.kernel = {ctx.kernel with time}

private theorem frame_bind {α β : Type} {x : SysM α} {f : α → SysM β}
    (left : Framed x) (right : ∀ a, Framed (f a)) : Framed (x >>= f) := by
  intro ctx value last accepted
  rw [StateT.run_bind] at accepted
  cases step : x.run ctx with
  | error err => rw [step] at accepted; contradiction
  | ok result =>
    obtain ⟨a, mid⟩ := result
    rw [step] at accepted
    obtain ⟨_, midEq⟩ := left _ _ _ step
    obtain ⟨time, lastEq⟩ := right a _ _ _ accepted
    exact ⟨time, by rw [lastEq, midEq]⟩

private theorem frame_pure {α : Type} (a : α) : Framed (pure a) := by
  rintro _ _ _ ⟨⟩
  exact ⟨_, rfl⟩

private theorem frame_throw {α : Type} (stop : Stop) : Framed (throw stop : SysM α) := by
  rintro _ _ _ ⟨⟩

private theorem frame_answer : Framed readAnswer := by
  rintro ⟨k, answers, events, pending, cpu⟩ _ _ result
  cases answers <;> cases result <;> exact ⟨_, rfl⟩

private theorem frame_readTime (clock : Clock) : Framed (Time.readTime clock) := by
  unfold Time.readTime
  apply frame_bind frame_answer
  intro sec
  cases sec <;> try apply frame_throw
  apply frame_bind frame_answer
  intro ns
  cases ns <;> try apply frame_throw
  dsimp only
  split
  · apply frame_throw
  · apply frame_bind (x := (get : SysM Context)) (by rintro _ _ _ ⟨⟩; exact ⟨_, rfl⟩)
    intro ctx
    split
    · apply frame_bind (x := setTime _) (by rintro _ _ _ ⟨⟩; exact ⟨_, rfl⟩)
      intro; apply frame_pure
    · apply frame_throw

theorem read_time_kernel {clock : Clock} {ctx after : Context} {sample : TimeSpec}
    (ran : (Time.readTime clock).run ctx = .ok (sample, after)) :
    ∃ time, after.kernel = {ctx.kernel with time} :=
  frame_readTime clock ctx sample after ran

/-- A successful timer wake never changes a pipe or a readable description.
This uses the kernel's actual clock observation (including rejection of an early wake). -/
theorem sleep_resume_time {sleep : Sleep} {ctx last : Context} {value : Outcome}
    (accepted : (Time.Nanosleep.resume sleep).run ctx = .ok (value, last)) :
    ∃ time, last.kernel = {ctx.kernel with time} := by
  apply (show Framed (Time.Nanosleep.resume sleep) from ?_) _ _ _ accepted
  change Framed ((fun _ => ()) <$> Time.readAtOrAfter sleep.deadline >>= fun _ => pure _)
  apply frame_bind
  · intro ctx value last run
    rw [StateT.run_map] at run
    have reading : Framed (Time.readAtOrAfter sleep.deadline) := by
      unfold Time.readAtOrAfter
      apply frame_bind (frame_readTime _)
      intro sample
      split <;> first | apply frame_throw | apply frame_pure
    cases observed : (Time.readAtOrAfter sleep.deadline).run ctx with
    | error err => rw [observed] at run; contradiction
    | ok pair =>
      obtain ⟨sample, next⟩ := pair
      rw [observed] at run
      cases run
      exact reading _ _ _ observed
  · intro; apply frame_pure

theorem sleep_resume_result {sleep : Sleep} {ctx last : Context} {value : Outcome}
    (accepted : (Time.Nanosleep.resume sleep).run ctx = .ok (value, last)) :
    value = .returns 0 ∧ last.kernel.pipes = ctx.kernel.pipes ∧ last.kernel.openFiles = ctx.kernel.openFiles := by
  obtain ⟨_, eq⟩ := sleep_resume_time accepted
  refine ⟨?_, by rw [eq], by rw [eq]⟩
  unfold Time.Nanosleep.resume at accepted
  rw [StateT.run_bind] at accepted
  cases expired : (Time.readExpiry (some sleep.deadline)).run ctx with
  | error err => rw [expired] at accepted; contradiction
  | ok pair =>
    rw [expired] at accepted
    cases accepted
    rfl

end ProvableZdr.Gate.Contracts.Sink
