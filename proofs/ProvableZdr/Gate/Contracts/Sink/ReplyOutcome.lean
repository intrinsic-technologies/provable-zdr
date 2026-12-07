import LinuxUser.Syscalls.Wait4
import LinuxUser.Syscalls.Time.Nanosleep

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUser.Syscalls

def ReturnedOrBlocked (out : Outcome) := (∃ n, out = .returns n) ∨ out = .blocked

private def ReturnsOnly {α} (a : SysM α) (p : α → Prop) : Prop := ∀ ctx value after,
  a.run ctx = .ok (value,after) → p value

private theorem then_returns {α β} {a : SysM α} {f : α → SysM β} {p : β → Prop}
    (next : ∀ x, ReturnsOnly (f x) p) : ReturnsOnly (a >>= f) p := by
  intro ctx value after ran
  rw [StateT.run_bind] at ran
  cases step : a.run ctx with
  | error fault => rw [step] at ran; contradiction
  | ok pair =>
    obtain ⟨x,mid⟩ := pair
    rw [step] at ran
    exact next x mid value after ran

private theorem pure_returns {α} {p : α → Prop} {x : α} (post : p x) : ReturnsOnly (pure x) p := by
  rintro _ _ _ ⟨⟩
  exact post

private theorem block_returns (wait : Wait) : ReturnsOnly (block wait) ReturnedOrBlocked := by
  unfold block
  apply then_returns; intro entry
  apply then_returns; intro _
  exact pure_returns (Or.inr rfl)

private theorem return_value (n : BitVec 64) : ReturnsOnly (pure (.returns n)) ReturnedOrBlocked :=
  pure_returns (.inl ⟨n,rfl⟩)

private theorem throws_first {α β} {p : β → Prop} (fault : Stop) (tail : α → SysM β) :
    ReturnsOnly (throw fault >>= tail) p := by
  rintro _ _ _ ⟨⟩

local macro "wait_body_outcomes" : tactic => `(tactic| (
  apply then_returns; intro caller
  apply then_returns; intro ctx
  dsimp only
  split
  · repeat' first | apply return_value | apply block_returns | split
  · apply then_returns; rintro ⟨_,_,_⟩
    apply then_returns; intro own
    split
    · apply throws_first
    apply then_returns; intro _
    split
    · apply then_returns; intro word
      apply then_returns; intro ok
      split
      · apply return_value
      · split
        · apply then_returns; intro copied; split <;> apply return_value
        · apply return_value
    · split
      · apply then_returns; intro copied; split <;> apply return_value
      · apply return_value))

theorem wait_entry_outcome (raw : RawArguments) {ctx after out}
    (ran : (Wait4.execute raw).run ctx = .ok (out,after)) : ReturnedOrBlocked out := by
  suffices h : ReturnsOnly (Wait4.execute raw) ReturnedOrBlocked from h _ _ _ ran
  unfold Wait4.execute
  dsimp only
  split
  · apply return_value
  split
  · apply return_value
  split
  · apply throws_first
  split
  · simp only [pure_bind]
    wait_body_outcomes
  · split
    · simp only [pure_bind]
      wait_body_outcomes
    · apply throws_first

theorem sleep_entry_outcome (args : Time.Nanosleep.Arguments) {ctx after out}
    (ran : (Time.Nanosleep.execute args).run ctx = .ok (out,after)) : ReturnedOrBlocked out := by
  suffices h : ReturnsOnly (Time.Nanosleep.execute args) ReturnedOrBlocked from h _ _ _ ran
  unfold Time.Nanosleep.execute
  apply then_returns; intro clock
  cases clock with
  | none => apply return_value
  | some clock =>
    apply then_returns; intro stamp
    cases stamp with
    | none => apply return_value
    | some stamp =>
      dsimp only
      split
      · apply return_value
      apply then_returns; intro _
      split
      · apply block_returns
      · apply then_returns; intro deadline
        apply then_returns; intro task
        apply block_returns

end ProvableZdr.Gate.Contracts.Sink
