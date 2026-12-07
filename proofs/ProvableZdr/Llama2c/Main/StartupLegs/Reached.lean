import ProvableZdr.Llama2c.Game.Cuts

/-! # Reachability along an accepted step

`At` asks that a cut state be reached from the launch by a decision list ending in `.exhausted`.
An accepted step without events extends such a list by one decision. -/

namespace ProvableZdr.Llama2c.Composition

open LinuxUser ProvableZdr.Spec ProvableZdr.Spec.Llama2c

theorem trace_snoc {s t : KernelState} {d : Decision} :
    ∀ {ds : List Decision}, (Ladder.trace P s ds).ending = .exhausted →
      LinuxUser.Engine.step P (Ladder.trace P s ds).state d = .next t [] →
      (Ladder.trace P s (ds ++ [d])).ending = .exhausted ∧ (Ladder.trace P s (ds ++ [d])).state = t := by
  intro ds
  induction ds generalizing s with
  | nil =>
    intro _ step
    simp only [Ladder.trace] at step
    simp [Ladder.trace, step, Ladder.exitStatus?]
  | cons d₀ rest ih =>
    intro done_ step
    simp only [List.cons_append, Ladder.trace] at done_ step ⊢
    cases h : LinuxUser.Engine.step P s d₀ with
    | reject | gap _ | brokenInvariant _ => simp [h] at done_
    | next u events =>
      simp only [h] at done_ step ⊢
      by_cases ex : (Ladder.exitStatus? events).isSome = true
      · simp [ex] at done_
      · simp only [ex, Bool.false_eq_true, ite_false] at done_ step ⊢
        exact ih done_ step

theorem Reached.step {l : Launch} {s t : KernelState} {d : Decision} (h : Reached l s)
    (step : LinuxUser.Engine.step P s d = .next t []) : Reached l t := by
  obtain ⟨ds, done_, rfl⟩ := h
  exact ⟨ds ++ [d], trace_snoc done_ step⟩

theorem Reached.launch (l : Launch) : Reached l l.initial := ⟨[], rfl, rfl⟩

end ProvableZdr.Llama2c.Composition
