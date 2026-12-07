import ProvableZdr.Llama2c.CallLegs.OrdinaryTravel

namespace ProvableZdr.Llama2c.Composition.CallLegs

open LinuxUser ProvableZdr.Spec Concrete OrdinaryTravel

/-- Append a single accepted, event-free decision to the physical launch trace. -/
theorem appendDecision {s t : KernelState} {ds : List Decision} {d : Decision}
    (normal : (Ladder.trace P s ds).ending = .exhausted)
    (go : Engine.step P (Ladder.trace P s ds).state d = .next t []) :
    (Ladder.trace P s (ds ++ [d])).ending = .exhausted ∧
      (Ladder.trace P s (ds ++ [d])).state = t := by
  induction ds generalizing s with
  | nil =>
    change Engine.step P s d = .next t [] at go
    simp [Ladder.trace, go, Ladder.exitStatus?]
  | cons first ds ih =>
    cases step : Engine.step P s first with
    | reject | gap | brokenInvariant => simp [Ladder.trace, step] at normal
    | next u events =>
      cases exited : (Ladder.exitStatus? events).isSome with
      | true => simp [Ladder.trace, step, exited] at normal
      | false =>
        simp only [Ladder.trace, step, exited, Bool.false_eq_true, ↓reduceIte] at normal go
        simpa only [List.cons_append, Ladder.trace, step, exited, Bool.false_eq_true, ↓reduceIte] using
          ih normal go

/-- An actual decision prefix that stays outside the three public heap entries.
    Accepted schedules are retained at their original positions. -/
structure OutsidePrefix (l : Launch) (before turns : List Decision) : Prop where
  exhausted : (Ladder.trace P l.initial (before ++ turns)).ending = .exhausted
  away : ∀ front d back, turns = front ++ d :: back →
    let s := atPrefix l (before ++ front)
    publicRequest s (Machine.ThreadContext.capture s).RIP = none

theorem OutsidePrefix.ofOrdinary {l before turns} (run : OrdinaryRun l before turns) :
    OutsidePrefix l before turns :=
  ⟨run.exhausted, fun front d back eq => (run.step front d back eq).2⟩

theorem OutsidePrefix.start {l ds} (normal : (Ladder.trace P l.initial ds).ending = .exhausted) :
    OutsidePrefix l ds [] := by
  refine ⟨by simpa using normal, ?_⟩
  intro front d back eq
  simp at eq

theorem OutsidePrefix.noEntry {l before turns} (run : OutsidePrefix l before turns) :
    NoEntry l before (before ++ turns) := by
  rintro ds ⟨front,rfl⟩ ⟨rest,eq⟩ strict ⟨pc,_,atPc,req⟩
  have parts : turns = front ++ rest := List.append_cancel_left (by simpa only [List.append_assoc] using eq.symm)
  cases rest with
  | nil => simp [parts] at strict
  | cons d back =>
    have absent := run.away front d back parts
    dsimp only at absent
    rw [atPc.rip, req] at absent
    contradiction

/-- Before the first heap call, an ordinary wrapper preserves the stronger
    empty history, on the complete decision prefix including schedules. -/
theorem OutsidePrefix.noHeapSinceLaunch {l ds turns} (run : OutsidePrefix l ds turns)
    (initial : NoEntry l [] ds) : NoEntry l [] (ds ++ turns) := by
  intro entry first last strict
  have prior : ds <+: ds ++ turns := ⟨turns, rfl⟩
  by_cases earlier : entry.length < ds.length
  · exact initial entry first (List.prefix_of_prefix_length_le last prior (Nat.le_of_lt earlier)) earlier
  · exact run.noEntry entry (List.prefix_of_prefix_length_le prior last (Nat.le_of_not_gt earlier)) last strict

/-- Extend the very same prefix by any accepted event-free decision. -/
theorem OutsidePrefix.next {l ds turns d t} (prior : OutsidePrefix l ds turns)
    (go : Engine.step P (atPrefix l (ds ++ turns)) d = .next t [])
    (away : publicRequest (atPrefix l (ds ++ turns)) (atPrefix l (ds ++ turns)).RIP = none) :
    OutsidePrefix l ds (turns ++ [d]) ∧ atPrefix l (ds ++ (turns ++ [d])) = t := by
  obtain ⟨normal, state⟩ := appendDecision prior.exhausted go
  rw [List.append_assoc] at normal state
  refine ⟨⟨normal, ?_⟩, state⟩
  intro front decision back eq
  rcases List.eq_nil_or_concat back with rfl | ⟨middle, last, rfl⟩
  · obtain rfl := List.append_inj_left' eq rfl
    obtain rfl := List.singleton_inj.mp (List.append_cancel_left eq)
    exact away
  · simp only [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at eq
    exact prior.away front decision middle (List.append_inj_left' eq rfl)

end ProvableZdr.Llama2c.Composition.CallLegs
