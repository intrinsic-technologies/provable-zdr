import ProvableZdr.Llama2c.Game.Entry

namespace ProvableZdr.Llama2c.Composition

open LinuxUser ProvableZdr.Spec ProvableZdr.Spec.Llama2c
open LinuxUserProofs.VM (NoOutsidePipeActions)

variable {initial s : KernelState} {tid : Tid} {p : Ports}

theorem Step.extend {A B : KernelState → Nat → Prop} {b extra : Nat} {d : Decision}
    (h : Step initial tid p A s b d) (next : ∀ t n, A t n → B t (n + extra)) :
    Step initial tid p B s (b + extra) d := by
  unfold Step at *
  cases hs : LinuxUser.Engine.step P s d with
  | reject => trivial
  | gap _ | brokenInvariant _ => simp only [hs] at h
  | next t events =>
    simp only [hs] at h
    refine ⟨h.1, h.2.1, ?_⟩
    cases test : (Ladder.exitStatus? events).isSome <;> simp only [test, ite_true, Bool.false_eq_true, ite_false] at *
    · obtain ⟨eventsOk, n, hn, bound⟩ := h.2.2
      exact ⟨eventsOk, n + extra, next t n hn, by omega⟩
    · exact h.2.2

/-- The same counted game may start at any state along the route. -/
def Won (initial : KernelState) (tid : Tid) (p : Ports) (s : KernelState) (b : Nat) : Prop :=
  ∃ (g : Strategy initial tid p) (n : Nat), n ≤ b ∧ g.live s n

private theorem unfoldWon {b : Nat} (h : Won initial tid p s b) :
    Safe initial s tid p ∧ Advance s ∧
      ∀ d, NoOutsidePipeActions d → Step initial tid p (Won initial tid p) s b d := by
  obtain ⟨g, n, le, live⟩ := h
  refine ⟨g.safe live, g.advance live, fun d hd => ?_⟩
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
  exact (g.step live d hd).extend fun t k hk => ⟨g, k, by omega, hk⟩

/-- A segment accounts for every accepted decision without outside pipe-end actions
    (`NoOutsidePipeActions`) up to its normal handoff.
    Early exits and traps are checked against the original launch by 'Step'. -/
structure Segment (initial : KernelState) (tid : Tid) (p : Ports)
    (start stop : KernelState → Prop) where
  cost : Nat
  live : KernelState → Nat → Prop
  enter : ∀ s, start s → live s cost
  unfold : ∀ {s n}, live s n → stop s ∨
    (Safe initial s tid p ∧ Advance s ∧ ∀ d, NoOutsidePipeActions d → Step initial tid p live s n d)
  /-- Every live state before the handoff has the per-state facts (`StateFacts`). -/
  facts : ∀ {s n}, live s n → ¬ stop s → StateFacts s tid

/-- Reserve a single suffix budget across all normal returns of the segment.
    Rejected decisions, terminal exits and pre-exit traps follow the same Step rule. -/
theorem Segment.resume {start stop : KernelState → Prop} {tail : Nat}
    (seg : Segment initial tid p start stop)
    (k : ∀ t, stop t → Won initial tid p t tail) :
    ∀ s, start s → Won initial tid p s (seg.cost + tail) := by
  let live (t : KernelState) (b : Nat) := Won initial tid p t b ∨
    ∃ n, b = n + tail ∧ seg.live t n
  have liftWon {t b} (hw : Won initial tid p t b) :
      Safe initial t tid p ∧ Advance t ∧ ∀ d, NoOutsidePipeActions d → Step initial tid p live t b d := by
    obtain ⟨safe, adv, step⟩ := unfoldWon hw
    refine ⟨safe, adv, fun d hd => ?_⟩
    exact (step d hd).extend (extra := 0) fun _ _ h => Or.inl h
  have closed {t b} (h : live t b) :
      Safe initial t tid p ∧ Advance t ∧ ∀ d, NoOutsidePipeActions d → Step initial tid p live t b d := by
    rcases h with hw | ⟨n, rfl, hn⟩
    · exact liftWon hw
    · rcases seg.unfold hn with done_ | ⟨safe, adv, step⟩
      · obtain ⟨g, j, hj, hgj⟩ := k t done_
        exact liftWon ⟨g, j, by omega, hgj⟩
      · exact ⟨safe, adv, fun d hd => (step d hd).extend fun u i hi => Or.inr ⟨i, rfl, hi⟩⟩
  have facts {t b} (h : live t b) : StateFacts t tid := by
    rcases h with ⟨g, n, _, hg⟩ | ⟨n, rfl, hn⟩
    · exact g.facts hg
    · by_cases done_ : stop t
      · obtain ⟨g, j, _, hgj⟩ := k t done_
        exact g.facts hgj
      · exact seg.facts hn done_
  let g : Strategy initial tid p :=
    ⟨live, fun h => (closed h).1, fun h => (closed h).2.1, fun h => (closed h).2.2, facts⟩
  exact fun t ht => ⟨g, _, Nat.le_refl _, Or.inr ⟨_, rfl, seg.enter t ht⟩⟩

theorem entryOfWon {b : Nat} (h : Won initial tid p initial b) :
    Nonempty (EntryGame initial tid p) := by
  obtain ⟨g, n, _, start⟩ := h
  exact ⟨{g with start := ⟨n, start⟩}⟩

end ProvableZdr.Llama2c.Composition
