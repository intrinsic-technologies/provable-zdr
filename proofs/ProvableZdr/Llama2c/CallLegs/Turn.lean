import LinuxUserProofs.VM.Timer
import ProvableZdr.Llama2c.Game.Legs

namespace ProvableZdr.Llama2c.Composition.CallLegs

open LinuxUser ProvableZdr.Spec ProvableZdr.Spec.Llama2c
open LinuxUserProofs.VM (NoOutsidePipeActions)

/-- An intermediate point of a bounded segment ending at the same physical cut. -/
def ToCut (l : Launch) (stop : KernelState → Prop) (s : KernelState) (b : Nat) : Prop :=
  ∃ (seg : Segment l.initial l.tid l.ports (fun _ => False) stop) (n : Nat), n ≤ b ∧ seg.live s n

variable {l : Launch} {stop : KernelState → Prop} {s : KernelState} {b : Nat}

theorem ToCut.finish (hs : stop s) : ToCut l stop s b :=
  ⟨⟨0, fun t _ => stop t, fun _ h => h.elim, fun h => .inl h, fun h hs => (hs h).elim⟩, b, Nat.le_refl _, hs⟩

theorem ToCut.weaken (h : ToCut l stop s b) {c : Nat} (le : b ≤ c) : ToCut l stop s c := by
  obtain ⟨seg, n, hn, h⟩ := h
  exact ⟨seg, n, Nat.le_trans hn le, h⟩

theorem ToCut.ofSegment {start : KernelState → Prop} (seg : Segment l.initial l.tid l.ports start stop)
    (hs : start s) : ToCut l stop s seg.cost :=
  ⟨{seg with enter := fun _ h => h.elim}, _, Nat.le_refl _, seg.enter s hs⟩

private theorem ToCut.unfold (h : ToCut l stop s b) :
    stop s ∨ (Safe l.initial s l.tid l.ports ∧ Advance s ∧
      ∀ d, NoOutsidePipeActions d → Step l.initial l.tid l.ports (ToCut l stop) s b d) := by
  obtain ⟨seg, n, le, hn⟩ := h
  rcases seg.unfold hn with done_ | ⟨safe, adv, step⟩
  · exact .inl done_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  exact .inr ⟨safe, adv, fun d hd => (step d hd).extend fun _ i h => ⟨seg, i, by omega, h⟩⟩

/-- A state of a segment before its handoff has the per-state facts. -/
theorem ToCut.facts (h : ToCut l stop s b) (hs : ¬ stop s) : StateFacts s l.tid := by
  obtain ⟨seg, n, _, hn⟩ := h
  exact seg.facts hn hs

def segmentOfToCut {start : KernelState → Prop} (b : Nat)
    (enter : ∀ t, start t → ToCut l stop t b) : Segment l.initial l.tid l.ports start stop :=
  ⟨b, ToCut l stop, enter, ToCut.unfold, fun h hs => h.facts hs⟩

/-- The caller's physical invariant supplies exactly the two release observations at an accepted step. -/
def Observed (l : Launch) (s : KernelState) (d : Decision) : Prop :=
  (∀ q ∈ callAt s d, CallOk l.tid q.1 q.2) ∧
  (∀ q ∈ decodeAt s d, ∃ f, q.2 = .ok f ∧ AllowedIn q.1 f)

open LinuxUserProofs.VM

def RejectExternal : Decision → Bool
  | .network .. | .reapExternal .. => true
  | _ => false

/-- A remaining program proof that survives expiry. Its rank counts ordinary productive
    decisions. Trigger decisions spend a separate unit from the kernel's armed count. Outside
    pipe-end actions are not decisions of the game (`NoOutsidePipeActions`). -/
structure ExpiryInvariant (l : Launch) (stop : KernelState → Prop) where
  live : KernelState → Nat → Prop
  turn : ∀ {s n}, live s n → stop s ∨ (Safe l.initial s l.tid l.ports ∧ Advance s ∧
    ∀ d, (∀ file answers, d ≠ .trigger file answers) → NoOutsidePipeActions d →
      if RejectExternal d then LinuxUser.Engine.step P s d = .reject else Step l.initial l.tid l.ports live s n d)
  count : ∀ {s n d t es}, live s n → (∀ file answers, d ≠ .trigger file answers) →
    LinuxUser.Engine.step P s d = .next t es → armedCount t.external ≤ armedCount s.external
  expiry : ∀ {s n file answers t}, live s n →
    LinuxUser.Engine.step P s (.trigger file answers) = .next t [] → live t n
  /-- Every live state before the handoff has the per-state facts (`StateFacts`). -/
  facts : ∀ {s n}, live s n → ¬ stop s → StateFacts s l.tid

def ExpiryContinuation (l : Launch) (stop : KernelState → Prop) (s : KernelState) (b : Nat) : Prop :=
  ∃ (I : ExpiryInvariant l stop) (n : Nat), I.live s n ∧ n + armedCount s.external ≤ b

theorem ExpiryContinuation.toCut (h : ExpiryContinuation l stop s b) : ToCut l stop s b := by
  obtain ⟨I, n, hn, hb⟩ := h
  let live (t : KernelState) (k : Nat) := ∃ j, I.live t j ∧ j + armedCount t.external ≤ k
  have closed {t k} (ht : live t k) : stop t ∨ (Safe l.initial t l.tid l.ports ∧ Advance t ∧
      ∀ d, NoOutsidePipeActions d → Step l.initial l.tid l.ports live t k d) := by
    obtain ⟨j, hj, bound⟩ := ht
    rcases I.turn hj with done_ | ⟨safe, advance, other⟩
    · exact .inl done_
    refine .inr ⟨safe, advance, fun d passive => ?_⟩
    by_cases trigger : ∃ f a, d = .trigger f a
    · obtain ⟨f, a, rfl⟩ := trigger
      rcases engine_trigger_every P t f a with rej | ⟨opened, state, deadline, time, _, _, _, go, spent⟩
      · simp [Step, rej]
      simp only [Step, go, Ladder.exitStatus?, List.findSome?_nil, Option.isSome_none,
        Bool.false_eq_true, ite_false]
      refine ⟨by simp [callAt], by simp [decodeAt], .inl trivial, _, ⟨j, I.expiry hj go, Nat.le_refl _⟩, ?_⟩
      simp only [Ladder.productive, List.filter_cons_of_pos, List.filter_nil, List.length_cons,
        List.length_nil, Nat.zero_add]
      change j + armedCount (expiredKernel _ _ _ _ _) + 1 ≤ k
      omega
    have ordinary : ∀ f a, d ≠ .trigger f a := fun f a e => trigger ⟨f,a,e⟩
    have step := other d ordinary passive
    by_cases rejected : RejectExternal d = true
    · simp only [rejected, ↓reduceIte] at step
      simp [Step, step]
    simp only [rejected, ↓reduceIte] at step
    cases go : LinuxUser.Engine.step P t d with
    | reject => simp [Step, go]
    | gap _ => simp [Step, go] at step
    | brokenInvariant _ => simp [Step, go] at step
    | next u es =>
      simp only [Step, go] at step ⊢
      refine ⟨step.1, step.2.1, ?_⟩
      by_cases ended : (Ladder.exitStatus? es).isSome = true
      · simpa only [ended, ↓reduceIte] using step.2.2
      · simp only [ended, ↓reduceIte] at step ⊢
        obtain ⟨events, i, hi, paid⟩ := step.2.2
        have kept := I.count hj ordinary go
        exact ⟨events, _, ⟨i, hi, Nat.le_refl _⟩, by omega⟩
  exact ⟨⟨0, live, fun _ h => h.elim, closed, fun ⟨_, hj, _⟩ hs => I.facts hj hs⟩, b, Nat.le_refl _, n, hn, hb⟩

/-- Other decisions at an ordinary instruction or at a pending reply reject, except scheduling
    the already-current task, which costs zero and keeps the full physical state. -/
def Idle (s : KernelState) (d : Decision) : Prop :=
  LinuxUser.Engine.step P s d = .reject ∨
  (∃ t, d = .schedule t ∧ LinuxUser.Engine.step P s d = .next s [])

theorem advanceOfProductive {d : Decision} {t : KernelState}
    (h : LinuxUser.Engine.step P s d = .next t []) (productive : Ladder.productive [d] = 1) :
    Advance s := by
  refine ⟨[d], .inr ⟨?_, by omega⟩⟩
  simp [Ladder.trace, h, Ladder.exitStatus?]

/-- Lift one credited VM turn, keeping arbitrary zero-cost reschedules in the same segment. Outside
    pipe-end actions are not decisions of the game (`NoOutsidePipeActions`). -/
theorem ToCut.turn (safe : Safe l.initial s l.tid l.ports) (advance : Advance s)
    (move : ∀ d, NoOutsidePipeActions d → Idle s d ∨ ∃ t, LinuxUser.Engine.step P s d = .next t [] ∧
      Observed l s d ∧ ToCut l stop t b) (facts : StateFacts s l.tid) :
    ToCut l stop s (b+1) := by
  let live (t : KernelState) (k : Nat) := ToCut l stop t k ∨ (t = s ∧ k = b+1)
  have closed {t k} (h : live t k) : stop t ∨ (Safe l.initial t l.tid l.ports ∧ Advance t ∧
      ∀ d, NoOutsidePipeActions d → Step l.initial l.tid l.ports live t k d) := by
    rcases h with h | ⟨rfl, rfl⟩
    · rcases h.unfold with done_ | ⟨ht, a, steps⟩
      · exact .inl done_
      exact .inr ⟨ht, a, fun d hd => (steps d hd).extend (extra := 0) fun _ _ hn => .inl hn⟩
    refine .inr ⟨safe, advance, fun d hd => ?_⟩
    rcases move d hd with (rejected | ⟨tid, rfl, sched⟩) | ⟨u, next, obs, hu⟩
    · simp [Step, rejected]
    · simp only [Step, sched, Ladder.exitStatus?, List.findSome?_nil, Option.isSome_none,
        Bool.false_eq_true, ite_false]
      exact ⟨by simp [callAt], by simp [decodeAt], .inl (by trivial), b+1, .inr ⟨rfl, rfl⟩,
        by simp [Ladder.productive]⟩
    · change _ ∧ _ at obs
      simp only [Step, next]
      exact ⟨obs.1, obs.2, .inl (by trivial), b, .inl hu, by cases d <;> simp [Ladder.productive]⟩
  have stateFacts {t k} (h : live t k) (ht : ¬ stop t) : StateFacts t l.tid := by
    rcases h with h | ⟨rfl, rfl⟩
    · exact h.facts ht
    · exact facts
  exact ⟨⟨0, live, fun _ h => h.elim, closed, stateFacts⟩, b+1, Nat.le_refl _, .inr ⟨rfl, rfl⟩⟩

end ProvableZdr.Llama2c.Composition.CallLegs
