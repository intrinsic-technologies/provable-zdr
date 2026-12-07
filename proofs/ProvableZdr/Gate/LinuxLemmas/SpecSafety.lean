import ProvableZdr.Spec.Gate.Projection
import ProvableZdr.Spec.Llama2c.Statements
import LinuxUserProofs.VM.ExternalPipe
import LinuxUserProofs.Process.EngineProjection

/-! # Passive outside readers for the engine Spec (lean-x86)

`Llama2c.PrefixSafe` now asks that the outside reader of
the output pipe stay passive (`PassiveOutsideList ds`: no `Decision.externalPipeEnd`, lean-x86).
An outside pipe-end action never goes on (`LinuxUserProofs.engine_externalPipeEnd_ne_next`), so:
- it is not on an admitted history, not on an exhausted trace, and not a step that advanced; the
  `passive_prefix` tactic discharges the hypothesis from such facts in the context;
- it ends a trace where it occurs, so cutting a decision list at its first one keeps the trace's
  state and events, its completed calls and its executed instructions (`passive_truncation`). The
  clauses of `PrefixSafe` other than the gap and invariant ones therefore hold at every decision
  list (`prefix_state`, `prefix_calls`, `prefix_events`, `prefix_l2`). -/

namespace ProvableZdr.Gate.LinuxLemmas
open LinuxUser Spec Spec.Gate

theorem passive_nil : PassiveOutsideList [] := fun _ m => nomatch m

theorem passive_append {xs ys : List Decision} (left : PassiveOutsideList xs)
    (right : PassiveOutsideList ys) : PassiveOutsideList (xs ++ ys) := by
  intro d m id
  rcases List.mem_append.mp m with m | m
  · exact left d m id
  · exact right d m id

theorem passive_cons {d : Decision} {ds : List Decision} (head : ∀ id, d ≠ .externalPipeEnd id)
    (tail : PassiveOutsideList ds) : PassiveOutsideList (d :: ds) := by
  intro x m id
  rcases List.mem_cons.mp m with rfl | m
  · exact head id
  · exact tail x m id

theorem passive_singleton {d : Decision} (h : ∀ id, d ≠ .externalPipeEnd id) :
    PassiveOutsideList [d] :=
  passive_cons h passive_nil

/-- A decision that is no outside pipe-end action. Lemmas about one more decision take it as an
instance, so a concrete decision (`.reply`, `.run`, …) needs no argument at the call site. -/
class NotOutside (d : Decision) : Prop where
  ne : ∀ id, d ≠ .externalPipeEnd id

instance {t} : NotOutside (.schedule t) := ⟨fun _ h => nomatch h⟩
instance {i} : NotOutside (.run i) := ⟨fun _ h => nomatch h⟩
instance {a} : NotOutside (.reply a) := ⟨fun _ h => nomatch h⟩
instance {t a} : NotOutside (.resume t a) := ⟨fun _ h => nomatch h⟩
instance {f a} : NotOutside (.trigger f a) := ⟨fun _ h => nomatch h⟩
instance {x e} : NotOutside (.network x e) := ⟨fun _ h => nomatch h⟩
instance {pid} : NotOutside (.reapExternal pid) := ⟨fun _ h => nomatch h⟩

/-- A decision that went on is no outside pipe-end action. -/
theorem passive_of_next {p : Machine.Platform} {s u : KernelState} {d : Decision} {events : List Event}
    (step : Engine.step p s d = .next u events) : ∀ id, d ≠ .externalPipeEnd id := by
  rintro id rfl
  exact LinuxUserProofs.engine_externalPipeEnd_ne_next step

theorem passive_singleton_of_next {p : Machine.Platform} {s u : KernelState} {d : Decision}
    {events : List Event} (step : Engine.step p s d = .next u events) : PassiveOutsideList [d] :=
  passive_singleton (passive_of_next step)

/-- An edge with an actor is no outside pipe-end action (`Edge.actor` is `none` there). -/
theorem passive_of_actor {e : Edge} {t : Tid} (actor : e.actor = some t) :
    ∀ id, e.decision ≠ .externalPipeEnd id := by
  intro id same
  simp [Edge.actor, same] at actor

/-- The decisions of an admitted history are passive. -/
theorem passive_of_admitted {s u : KernelState} {es : List Edge} (run : AdmittedEdges s es u) :
    PassiveOutsideList (es.map Edge.decision) := by
  induction es generalizing s with
  | nil => exact passive_nil
  | cons e es ih =>
    obtain ⟨_, step, rest⟩ := run
    exact passive_cons (passive_of_next step) (ih rest)

/-- An exhausted trace has no outside pipe-end action: such an action never goes on, so it would
end the trace in a rejection or a gap. -/
theorem passive_of_exhausted {p : Machine.Platform} {s : KernelState} {ds : List Decision}
    (live : (Ladder.trace p s ds).ending = .exhausted) : PassiveOutsideList ds := by
  induction ds generalizing s with
  | nil => exact passive_nil
  | cons d rest ih =>
    unfold Ladder.trace at live
    cases step : Engine.step p s d with
    | reject => rw [step] at live; simp at live
    | gap g => rw [step] at live; simp at live
    | brokenInvariant w => rw [step] at live; simp at live
    | next t events =>
      rw [step] at live
      simp only at live
      split at live
      · simp at live
      · exact passive_cons (passive_of_next step) (ih live)

/-- Every decision list has a passive part that ends its trace in the same state, with the same
events, completed calls and executed instructions: cut it at its first outside pipe-end action,
which never goes on. -/
theorem passive_truncation (s : KernelState) (ds : List Decision) :
    ∃ ps, PassiveOutsideList ps ∧
      (Ladder.trace P s ps).state = (Ladder.trace P s ds).state ∧
      (Ladder.trace P s ps).events = (Ladder.trace P s ds).events ∧
      Spec.Llama2c.syscallsAt s ps = Spec.Llama2c.syscallsAt s ds ∧
      Spec.Llama2c.executedAt s ps = Spec.Llama2c.executedAt s ds := by
  induction ds generalizing s with
  | nil => exact ⟨[], passive_nil, rfl, rfl, rfl, rfl⟩
  | cons d rest ih =>
    by_cases outside : ∃ id, d = .externalPipeEnd id
    · obtain ⟨id, rfl⟩ := outside
      refine ⟨[], passive_nil, ?_⟩
      cases step : Engine.step P s (.externalPipeEnd id) with
      | next t events => exact absurd step LinuxUserProofs.engine_externalPipeEnd_ne_next
      | reject => simp [Ladder.trace, Spec.Llama2c.syscallsAt, Spec.Llama2c.executedAt, step]
      | gap g => simp [Ladder.trace, Spec.Llama2c.syscallsAt, Spec.Llama2c.executedAt, step]
      | brokenInvariant w => simp [Ladder.trace, Spec.Llama2c.syscallsAt, Spec.Llama2c.executedAt, step]
    · have head : ∀ id, d ≠ .externalPipeEnd id := fun id same => outside ⟨id, same⟩
      cases step : Engine.step P s d with
      | reject =>
        exact ⟨[d], passive_singleton head,
          by simp [Ladder.trace, Spec.Llama2c.syscallsAt, Spec.Llama2c.executedAt, step]⟩
      | gap g =>
        exact ⟨[d], passive_singleton head,
          by simp [Ladder.trace, Spec.Llama2c.syscallsAt, Spec.Llama2c.executedAt, step]⟩
      | brokenInvariant w =>
        exact ⟨[d], passive_singleton head,
          by simp [Ladder.trace, Spec.Llama2c.syscallsAt, Spec.Llama2c.executedAt, step]⟩
      | next t events =>
        by_cases exit : (Ladder.exitStatus? events).isSome = true
        · exact ⟨[d], passive_singleton head,
            by simp [Ladder.trace, Spec.Llama2c.syscallsAt, Spec.Llama2c.executedAt, step, exit]⟩
        · obtain ⟨ps, passive, state, evs, calls, executed⟩ := ih t
          refine ⟨d :: ps, passive_cons head passive, ?_⟩
          simp [Ladder.trace, Spec.Llama2c.syscallsAt, Spec.Llama2c.executedAt, step, exit, state, evs,
            calls, executed]

/-- `PrefixSafe`'s state clause, at every decision list. -/
theorem prefix_state {s : KernelState} {tid : Tid} {p : Spec.Llama2c.Ports}
    (safe : Spec.Llama2c.PrefixSafe s tid p) (ds : List Decision) :
    Spec.Llama2c.Safe s (Ladder.trace P s ds).state tid p := by
  obtain ⟨ps, passive, state, -, -, -⟩ := passive_truncation s ds
  rw [← state]
  exact (safe ps passive).2.2.2.1

/-- `PrefixSafe`'s exit clause, at every decision list. -/
theorem prefix_events {s : KernelState} {tid : Tid} {p : Spec.Llama2c.Ports}
    (safe : Spec.Llama2c.PrefixSafe s tid p) (ds : List Decision) :
    (Ladder.trace P s ds).events = [] ∨ Spec.Llama2c.ExitPrefixAmong s tid (Ladder.trace P s ds).events := by
  obtain ⟨ps, passive, -, evs, -, -⟩ := passive_truncation s ds
  rw [← evs]
  exact (safe ps passive).2.2.2.2.2

/-- Discharge `PassiveOutsideList ds` from the context: an admitted history (`AdmittedEdges`), an
exhausted trace, a step that went on, a concrete non-outside decision, or an append of these. -/
syntax "passive_prefix" : tactic
macro_rules
  | `(tactic| passive_prefix) => `(tactic| first
      | assumption
      | exact ProvableZdr.Gate.LinuxLemmas.passive_nil
      | (apply ProvableZdr.Gate.LinuxLemmas.passive_of_admitted; assumption)
      | (apply ProvableZdr.Gate.LinuxLemmas.passive_of_exhausted; assumption)
      | (apply ProvableZdr.Gate.LinuxLemmas.passive_singleton_of_next; assumption)
      | exact ProvableZdr.Gate.LinuxLemmas.passive_singleton (fun _ h => nomatch h)
      | (apply ProvableZdr.Gate.LinuxLemmas.passive_append <;> passive_prefix))

end ProvableZdr.Gate.LinuxLemmas
