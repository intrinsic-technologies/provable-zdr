import ProvableZdr.Llama2c.Game.SiteIntervals

namespace ProvableZdr.Llama2c.Composition.CallLegs

open LinuxUser Spec Concrete

private theorem tailExhausted {s : KernelState} {ds tail : List Decision}
    (h : (Ladder.trace P s (ds ++ tail)).ending = .exhausted) :
    (Ladder.trace P (Ladder.trace P s ds).state tail).ending = .exhausted := by
  induction ds generalizing s with
  | nil => exact h
  | cons d ds ih =>
    cases go : Engine.step P s d with
    | reject | gap | brokenInvariant => simp [Ladder.trace,go] at h
    | next t ev =>
      cases done_ : (Ladder.exitStatus? ev).isSome with
      | true => simp [Ladder.trace,go,done_] at h
      | false =>
        simp only [List.cons_append,Ladder.trace,go,done_,Bool.false_eq_true,ite_false] at h ⊢
        exact ih h

theorem initialExhausted {s : KernelState} {ds tail : List Decision}
    (h : (Ladder.trace P s (ds ++ tail)).ending = .exhausted) :
    (Ladder.trace P s ds).ending = .exhausted := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    cases go : Engine.step P s d with
    | reject | gap | brokenInvariant => simp [Ladder.trace,go] at h
    | next t ev =>
      cases done_ : (Ladder.exitStatus? ev).isSome with
      | true => simp [Ladder.trace,go,done_] at h
      | false =>
        simp only [List.cons_append,Ladder.trace,go,done_,Bool.false_eq_true,ite_false] at h ⊢
        exact ih h

/-- Inside an exhausted physical execution the next actual decision was accepted,
    and its event list contains no exit. -/
theorem prefixSuccessor {l ds d tail}
    (h : (Ladder.trace P l.initial (ds ++ d :: tail)).ending = .exhausted) :
    ∃ t es, Engine.step P (atPrefix l ds) d = .next t es ∧ (Ladder.exitStatus? es).isSome = false := by
  have next : (Ladder.trace P (atPrefix l ds) (d :: tail)).ending = .exhausted := tailExhausted h
  cases go : Engine.step P (atPrefix l ds) d with
  | reject | gap | brokenInvariant => simp [Ladder.trace,go] at next
  | next t es =>
    cases exited : (Ladder.exitStatus? es).isSome with
    | true => simp [Ladder.trace,go,exited] at next
    | false => exact ⟨t,es,rfl,exited⟩

/-- Induct on the remaining decisions, preserving their position through
    scheduler stutters and splitting at the first physical cut encountered. -/
theorem intervalOfSteps {l a b} (inside : List Decision → Prop)
    (start : ∀ ds, SiteBoundary l a ds → (Ladder.trace P l.initial ds).ending = .exhausted → inside ds)
    (sites : ∀ ds, inside ds → SiteFacts l ds)
    (step : ∀ ds d t es, inside ds → Engine.step P (atPrefix l ds) d = .next t es →
      (Ladder.exitStatus? es).isSome = false →
      inside (ds ++ [d]) ∨ ∃ c, b = some c ∧ SiteBoundary l c (ds ++ [d])) :
    SiteInterval l a b := by
  intro ds tail atStart exhausted
  have active := start ds atStart (initialExhausted exhausted)
  clear atStart
  induction tail generalizing ds with
  | nil =>
    exact .inl (by simpa using sites ds active)
  | cons d tail ih =>
    obtain ⟨t,es,go,noExit⟩ := prefixSuccessor exhausted
    rcases step ds d t es active go noExit with more | ⟨c,cut,next⟩
    · have normal : (Ladder.trace P l.initial ((ds ++ [d]) ++ tail)).ending = .exhausted := by
        simpa only [List.append_assoc,List.singleton_append] using exhausted
      rcases ih (ds := ds ++ [d]) normal more with observed | ⟨c,front,rest,cut,rfl,next⟩
      · exact .inl (by simpa only [List.append_assoc,List.singleton_append] using observed)
      · exact .inr ⟨c,d :: front,rest,cut,rfl,by simpa only [List.append_assoc,List.singleton_append] using next⟩
    · exact .inr ⟨c,[d],tail,cut,rfl,next⟩

end ProvableZdr.Llama2c.Composition.CallLegs
