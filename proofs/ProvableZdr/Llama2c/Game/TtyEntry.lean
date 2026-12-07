import ProvableZdr.Spec.Llama2c.TtyLaunch

/-! Composition of a counted entry contract with the two trace semantics used by the legacy v4 tty statement. -/

namespace ProvableZdr.Llama2c

open LinuxUser LinuxUserPrelude ProvableZdr.Spec ProvableZdr.Spec.Llama2c

/-- Observations attached to an accepted decision, before the machine takes it. -/
def callAt (s : KernelState) : Decision → List (KernelState × Ladder.Syscall)
  | .reply answers => ((Ladder.completedSyscall P s answers).map (s, ·)).toList
  | _ => []

def decodeAt (s : KernelState) : Decision → List (KernelState × Except String X86.Syntax.Form)
  | .run _ => [(s, X86.Decode.selectForm features64 (fetchBytes s))]
  | _ => []

/-- The entry proof supplies a decreasing instruction/reply budget and an invariant at the
machine boundary. Every accepted decision must meet the local call, decode and outcome rules. -/
structure EntryGame (initial : KernelState) (tid : Tid) (tty : TtyId) (ckpt tok : FileId) where
  live : KernelState → Nat → Prop
  start : ∃ b, live initial b
  safe : ∀ {s b}, live s b → TtySafe initial s tid tty ckpt tok
  advance : ∀ {s b}, live s b → ∃ ds,
    let tr := Ladder.trace P s ds
    tr.ending = .exited ∨ (tr.ending = .exhausted ∧ 0 < Ladder.productive ds)
  step : ∀ {s b}, live s b → ∀ d, match Engine.step P s d with
    | .reject => True
    | .gap _ | .brokenInvariant _ => False
    | .next s' events =>
      (∀ p ∈ callAt s d, TtyCallOk tid p.1 p.2) ∧
      (∀ p ∈ decodeAt s d, ∃ f, p.2 = .ok f ∧ AllowedIn p.1 f) ∧
      (if (Ladder.exitStatus? events).isSome then
        ExitedAmong initial tid events ∧ TtySafe initial s' tid tty ckpt tok ∧
          s'.external.tasks.isEmpty = true
      else events = [] ∧ ∃ b', live s' b' ∧ b' + Ladder.productive [d] ≤ b)

namespace EntryGame

variable {initial : KernelState} {tid : Tid} {tty : TtyId} {ckpt tok : FileId}
variable (G : EntryGame initial tid tty ckpt tok)

private theorem productive_cons (d : Decision) (ds : List Decision) :
    Ladder.productive (d :: ds) = Ladder.productive [d] + Ladder.productive ds := by
  cases d <;> simp [Ladder.productive, Nat.add_comm]

private structure Prefix (s : KernelState) (ds : List Decision) (b : Nat) : Prop where
  noGap : ∀ g, (Ladder.trace P s ds).ending ≠ .gap g
  noInvariant : ∀ why, (Ladder.trace P s ds).ending ≠ .brokenInvariant why
  code : ExecutedAllowedL2 s ds
  safe : TtySafe initial (Ladder.trace P s ds).state tid tty ckpt tok
  calls : ∀ p ∈ syscallsAt s ds, TtyCallOk tid p.1 p.2
  events : (Ladder.trace P s ds).events = [] ∨ ExitedAmong initial tid (Ladder.trace P s ds).events
  stopped : (Ladder.trace P s ds).ending = .exited →
    ExitedAmong initial tid (Ladder.trace P s ds).events ∧
      (Ladder.trace P s ds).state.external.tasks.isEmpty = true
  exhausted : (Ladder.trace P s ds).ending = .exhausted →
    ∃ b', G.live (Ladder.trace P s ds).state b' ∧ b' + Ladder.productive ds ≤ b

private theorem prefixFacts {s b} (hl : G.live s b) (ds : List Decision) : G.Prefix s ds b := by
  induction ds generalizing s b with
  | nil =>
    exact ⟨fun _ => by simp [Ladder.trace], fun _ => by simp [Ladder.trace], by simp [ExecutedAllowedL2, executedAt], G.safe hl,
      by simp [syscallsAt], .inl rfl, by simp [Ladder.trace],
      fun _ => ⟨b, hl, Nat.le_refl _⟩⟩
  | cons d ds ih =>
    have step := G.step hl d
    cases h : Engine.step P s d with
    | gap g | brokenInvariant g => simp [h] at step
    | reject =>
      constructor <;> simp_all [Ladder.trace, ExecutedAllowedL2, executedAt, syscallsAt, G.safe hl]
    | next s' ev =>
      simp only [h] at step
      obtain ⟨hc, hd, hn⟩ := step
      have calls : syscallsAt s (d :: ds) = (if (Ladder.exitStatus? ev).isSome then
          callAt s d else callAt s d ++ syscallsAt s' ds) := by
        cases d <;> simp [syscallsAt, h, callAt]
      have decodes : executedAt s (d :: ds) = (if (Ladder.exitStatus? ev).isSome then
          decodeAt s d else decodeAt s d ++ executedAt s' ds) := by
        cases d <;> simp [executedAt, h, decodeAt]
      cases hx : (Ladder.exitStatus? ev).isSome with
      | true =>
        simp only [hx, ite_true] at hn calls decodes
        obtain ⟨he, hsafe, hempty⟩ := hn
        constructor <;> simp only [Ladder.trace, h, hx, ite_true, ExecutedAllowedL2, decodes, calls]
        · simp
        · simp
        · exact hd
        · exact hsafe
        · exact hc
        · exact .inr he
        · exact fun _ => ⟨he, hempty⟩
        · simp
      | false =>
        simp only [hx, Bool.false_eq_true, ite_false] at hn calls decodes
        obtain ⟨rfl, b', hl', hb⟩ := hn
        have rest := ih hl'
        have tr : Ladder.trace P s (d :: ds) = Ladder.trace P s' ds := by simp [Ladder.trace, h, hx]
        constructor
        · simpa only [tr] using rest.noGap
        · simpa only [tr] using rest.noInvariant
        · intro p hp
          rw [decodes, List.mem_append] at hp
          exact hp.elim (hd p) (rest.code p)
        · simpa only [tr] using rest.safe
        · intro p hp
          rw [calls, List.mem_append] at hp
          exact hp.elim (hc p) (rest.calls p)
        · simpa only [tr] using rest.events
        · simpa only [tr] using rest.stopped
        · rw [tr, productive_cons]
          intro he
          obtain ⟨k, hk, hb'⟩ := rest.exhausted he
          exact ⟨k, hk, by omega⟩

include G

theorem prefixSafe : L2PrefixSafeFor initial tid tty ckpt tok := by
  obtain ⟨b, hb⟩ := G.start
  intro ds
  have h := G.prefixFacts hb ds
  exact ⟨h.noGap, h.code, h.safe, h.calls, h.events⟩

theorem runs : L2RunsFor initial tid tty ckpt tok := by
  obtain ⟨b, hb⟩ := G.start
  constructor
  · intro decisions n he
    obtain ⟨_, hl, _⟩ := (G.prefixFacts hb _).exhausted he
    exact G.advance hl
  · intro decisions hf hn
    obtain ⟨n, hcount⟩ := hf (b + 1)
    let ds := Ladder.decisionsBefore decisions n
    have h := G.prefixFacts hb ds
    have he : (Ladder.trace P initial ds).ending = .exited := by
      cases e : (Ladder.trace P initial ds).ending with
      | gap g => exact (h.noGap g e).elim
      | brokenInvariant why => exact (h.noInvariant why e).elim
      | rejected => exact (hn n e).elim
      | exhausted =>
        obtain ⟨k, _, hk⟩ := h.exhausted e
        change b + 1 ≤ Ladder.productive ds at hcount
        omega
      | exited => rfl
    exact ⟨n, _, rfl, he, (h.stopped he).1, h.calls, fun i _ => (G.prefixFacts hb
      (Ladder.decisionsBefore decisions i)).safe⟩

/-- Engine.trace also ignores the unused decisions when an allowed exit removes the last task. -/
theorem noGaps : NoGapsAmong initial tid (NoGapsPostL2 initial tty) := by
  obtain ⟨_, hl⟩ := G.start
  intro ds same
  clear same
  suffices all : ∀ {s b}, G.live s b →
      match Engine.trace P s ds with
      | .reject => True
      | .gap _ | .brokenInvariant _ => False
      | .next final events => events = [] ∨ (ExitedAmong initial tid events ∧
          NoGapsPostL2 initial tty final) from all hl
  induction ds with
  | nil => exact fun _ => .inl rfl
  | cons d ds ih =>
    intro s b live
    rw [Engine.trace]
    by_cases empty : s.external.tasks.isEmpty = true
    · simp [empty]
    · simp only [empty, Bool.false_eq_true, ite_false]
      have step := G.step live d
      cases hs : Engine.step P s d with
      | reject => trivial
      | gap _ | brokenInvariant _ => simp only [hs] at step
      | next s' ev =>
        simp only [hs] at step
        cases hx : (Ladder.exitStatus? ev).isSome with
        | true =>
          simp only [hx, ite_true] at step
          obtain ⟨he, hsafe, empty⟩ := step.2.2
          have done_ : Engine.trace P s' ds = .next s' [] := by
            cases ds <;> simp [Engine.trace, empty]
          simpa only [done_, List.append_nil] using
            (Or.inr ⟨he, hsafe.files, hsafe.otherTtys, hsafe.bounded⟩ :
              ev = [] ∨ (ExitedAmong initial tid ev ∧ NoGapsPostL2 initial tty s'))
        | false =>
          simp only [hx, Bool.false_eq_true, ite_false] at step
          obtain ⟨rfl, _, live', _⟩ := step.2.2
          have later := ih live'
          dsimp only
          cases ht : Engine.trace P s' ds with
          | reject => trivial
          | gap _ | brokenInvariant _ => simp only [ht] at later
          | next _ _ => simpa only [ht, List.nil_append] using later

end EntryGame
end ProvableZdr.Llama2c
