import ProvableZdr.Spec.Llama2c.Statements
import LinuxUserProofs.VM.Trace
import LinuxUserProofs.VM.ExternalPipe
import ProvableZdr.Llama2c.Game.StateFacts

/-! Composition of a counted entry contract with the complete and finite traces in Spec v5.

The game answers every decision but an outside pipe-end action (`NoOutsidePipeActions`): the
statements assume the outside reader passive (`PassiveOutside`, `PassiveOutsideList`), and in the
deployment such an action stops at a gap (pipe 1 has an outside reader). -/

namespace ProvableZdr.Llama2c.Composition

open LinuxUser LinuxUserPrelude ProvableZdr.Spec ProvableZdr.Spec.Llama2c
open LinuxUserProofs.VM (NoOutsidePipeActions)

/-- Observations attached to an accepted decision, before the machine takes it. -/
def callAt (s : KernelState) : Decision → List (KernelState × Ladder.Syscall)
  | .reply answers => ((Ladder.completedSyscall P s answers).map (s, ·)).toList
  | _ => []

def decodeAt (s : KernelState) : Decision → List (KernelState × Except String X86.Syntax.Form)
  | .run _ => [(s, X86.Decode.selectForm features64 (fetchBytes s))]
  | _ => []

/-- A prefix of fatal trap delivery may end before the exit. The task which emits
    these events is identified in the original launch. -/
def Traps (initial : KernelState) (tid : Tid) (es : List Event) : Prop :=
  ∃ t, initial.external.task? tid = some t ∧ ∀ e ∈ es, ∃ trap, e = .trap tid trap

private theorem prependExit {s : KernelState} {tid : Tid} {xs ys : List Event}
    (hx : Traps s tid xs) (hy : ExitedAmong s tid ys) : ExitedAmong s tid (xs ++ ys) := by
  obtain ⟨_, _, first⟩ := hx
  obtain ⟨t, st, ts, ht, ok, traps, rfl⟩ := hy
  exact ⟨t, st, xs ++ ts, ht, ok, fun e he => (List.mem_append.mp he).elim (first e) (traps e),
    (List.append_assoc ..).symm⟩

private theorem prependPrefix {s : KernelState} {tid : Tid} {xs ys : List Event}
    (hx : Traps s tid xs) (hy : ys = [] ∨ ExitPrefixAmong s tid ys) :
    ExitPrefixAmong s tid (xs ++ ys) := by
  rcases hy with rfl | h | h
  · rw [List.append_nil]; exact .inl hx
  · obtain ⟨t, ht, first⟩ := hx
    exact .inl ⟨t, ht, fun e he => (List.mem_append.mp he).elim (first e) (h.choose_spec.2 e)⟩
  · exact .inr (prependExit hx h)

def Advance (s : KernelState) : Prop :=
  ∃ ds, let tr := Ladder.trace P s ds
        tr.ending = .exited ∨ (tr.ending = .exhausted ∧ 0 < Ladder.productive ds)

/-- Obligations of an accepted machine step including a possible trap before exit. -/
def Step (initial : KernelState) (tid : Tid) (p : Ports) (live : KernelState → Nat → Prop)
    (s : KernelState) (b : Nat) (d : Decision) : Prop :=
  match LinuxUser.Engine.step P s d with
  | .reject => True
  | .gap _ | .brokenInvariant _ => False
  | .next s' events =>
    (∀ q ∈ callAt s d, CallOk tid q.1 q.2) ∧
    (∀ q ∈ decodeAt s d, ∃ f, q.2 = .ok f ∧ AllowedIn q.1 f) ∧
    (if (Ladder.exitStatus? events).isSome then
      ExitedAmong initial tid events ∧ Safe initial s' tid p ∧ PendingCallAllowed s' tid
    else (events = [] ∨ Traps initial tid events) ∧ ∃ b', live s' b' ∧ b' + Ladder.productive [d] ≤ b)

/-- A counted game over the decisions without outside pipe-end actions (`NoOutsidePipeActions`). -/
structure Strategy (initial : KernelState) (tid : Tid) (p : Ports) where
  live : KernelState → Nat → Prop
  safe : ∀ {s b}, live s b → Safe initial s tid p
  advance : ∀ {s b}, live s b → Advance s
  step : ∀ {s b}, live s b → ∀ d, NoOutsidePipeActions d → Step initial tid p live s b d
  /-- Every live state has the per-state facts (`StateFacts`: the task, current in user mode,
      is ready to step). -/
  facts : ∀ {s b}, live s b → StateFacts s tid

structure EntryGame (initial : KernelState) (tid : Tid) (p : Ports) extends Strategy initial tid p where
  start : ∃ b, live initial b

/-! ## The passive outside reader -/

/-- A decision that is no outside pipe-end action (one decision of `PassiveOutside`). -/
theorem noOutsidePipeActions_of_ne {d : Decision} (h : ∀ id, d ≠ .externalPipeEnd id) :
    NoOutsidePipeActions d := by
  cases d <;> first | trivial | exact h _ rfl

/-- The first `n` decisions of a passive sequence have no outside pipe-end action. -/
theorem passive_before {decisions : Nat → Decision} (h : PassiveOutside decisions) (n : Nat) :
    ∀ d ∈ Ladder.decisionsBefore decisions n, NoOutsidePipeActions d := by
  intro d hd
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hd
  exact noOutsidePipeActions_of_ne (h j)

/-- A passive decision list has no outside pipe-end action. -/
theorem passive_list {ds : List Decision} (h : PassiveOutsideList ds) :
    ∀ d ∈ ds, NoOutsidePipeActions d :=
  fun d hd => noOutsidePipeActions_of_ne (h d hd)

/-- **An exhausted run has no outside pipe-end action**: such an action never goes on
(`engine_externalPipeEnd_ne_next`), so it ends a run in a rejection or a gap. -/
theorem passive_of_exhausted (q : Machine.Platform) :
    ∀ (s : KernelState) (ds : List Decision),
      (Ladder.trace q s ds).ending = .exhausted → ∀ d ∈ ds, NoOutsidePipeActions d
  | _, [], _ => by simp
  | s, d :: rest, h => by
    unfold Ladder.trace at h
    cases hstep : LinuxUser.Engine.step q s d with
    | reject => rw [hstep] at h; simp at h
    | gap g => rw [hstep] at h; simp at h
    | brokenInvariant w => rw [hstep] at h; simp at h
    | next t events =>
      rw [hstep] at h
      simp only at h
      split at h
      · simp at h
      · intro d' hd'
        rcases List.mem_cons.mp hd' with rfl | hd'
        · exact noOutsidePipeActions_of_ne fun id hid => by
            subst hid
            exact LinuxUserProofs.engine_externalPipeEnd_ne_next hstep
        · exact passive_of_exhausted q t rest h d' hd'

namespace EntryGame

variable {initial : KernelState} {tid : Tid} {p : Ports}
variable (G : EntryGame initial tid p)

private theorem productive_cons (d : Decision) (ds : List Decision) :
    Ladder.productive (d :: ds) = Ladder.productive [d] + Ladder.productive ds := by
  cases d <;> simp [Ladder.productive, Nat.add_comm]

private structure Prefix (s : KernelState) (ds : List Decision) (b : Nat) : Prop where
  noGap : ∀ g, (Ladder.trace P s ds).ending ≠ .gap g
  sound : ∀ w, (Ladder.trace P s ds).ending ≠ .brokenInvariant w
  code : ExecutedAllowedL2 s ds
  safe : Safe initial (Ladder.trace P s ds).state tid p
  calls : ∀ p ∈ syscallsAt s ds, CallOk tid p.1 p.2
  events : (Ladder.trace P s ds).events = [] ∨ ExitPrefixAmong initial tid (Ladder.trace P s ds).events
  stopped : (Ladder.trace P s ds).ending = .exited →
    ExitedAmong initial tid (Ladder.trace P s ds).events
  exhausted : (Ladder.trace P s ds).ending = .exhausted →
    ∃ b', G.live (Ladder.trace P s ds).state b' ∧ b' + Ladder.productive ds ≤ b

private theorem prefixFacts {s b} (hl : G.live s b) (ds : List Decision)
    (hds : ∀ d ∈ ds, NoOutsidePipeActions d) : G.Prefix s ds b := by
  induction ds generalizing s b with
  | nil =>
    exact ⟨fun _ => by simp [Ladder.trace], by simp [Ladder.trace], by simp [ExecutedAllowedL2, executedAt], G.safe hl,
      by simp [syscallsAt], .inl rfl, by simp [Ladder.trace],
      fun _ => ⟨b, hl, Nat.le_refl _⟩⟩
  | cons d ds ih =>
    have step := G.step hl d (hds d (List.mem_cons_self ..))
    unfold Step at step
    cases h : LinuxUser.Engine.step P s d with
    | gap g => simp [h] at step
    | brokenInvariant w => simp [h] at step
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
        obtain ⟨he, hsafe, -⟩ := hn
        constructor <;> simp only [Ladder.trace, h, hx, ite_true, ExecutedAllowedL2, decodes, calls]
        · simp
        · simp
        · exact hd
        · exact hsafe
        · exact hc
        · exact .inr (.inr he)
        · exact fun _ => he
        · simp
      | false =>
        simp only [hx, Bool.false_eq_true, ite_false] at hn calls decodes
        obtain ⟨traps, b', hl', hb⟩ := hn
        have rest := ih hl' (fun d' h' => hds d' (List.mem_cons_of_mem _ h'))
        constructor <;> try simp only [Ladder.trace, h, hx, Bool.false_eq_true, ite_false]
        · exact rest.noGap
        · exact rest.sound
        · intro q hq
          rw [decodes, List.mem_append] at hq
          exact hq.elim (hd q) (rest.code q)
        · exact rest.safe
        · intro q hq
          rw [calls, List.mem_append] at hq
          exact hq.elim (hc q) (rest.calls q)
        · rcases traps with rfl | ht
          · simpa using rest.events
          · exact .inr (prependPrefix ht rest.events)
        · intro ended
          rcases traps with rfl | ht
          · simpa using rest.stopped ended
          · exact prependExit ht (rest.stopped ended)
        · rw [productive_cons]
          intro he
          obtain ⟨k, hk, hb'⟩ := rest.exhausted he
          exact ⟨k, hk, by omega⟩

include G

theorem prefixSafe : PrefixSafe initial tid p := by
  obtain ⟨b, hb⟩ := G.start
  intro ds passive
  have h := G.prefixFacts hb ds (passive_list passive)
  exact ⟨h.noGap, h.sound, h.code, h.safe, h.calls, h.events⟩

/-- **The per-state facts at the end of every exhausted prefix**: such a prefix ends in a live
    state (`Prefix.exhausted`), which has `StateFacts`. -/
theorem prefixStateFacts : ∀ ds, (Ladder.trace P initial ds).ending = .exhausted →
    StateFacts (Ladder.trace P initial ds).state tid := by
  obtain ⟨b, hb⟩ := G.start
  intro ds he
  obtain ⟨_, hl, _⟩ := (G.prefixFacts hb ds (passive_of_exhausted P initial ds he)).exhausted he
  exact G.facts hl

/-- **The call fact at the end of every prefix the game answers.** An exhausted prefix ends in a
    live state, which has `StateFacts`; a rejected one stops at such a state; an exit has the
    fact by `Step`. -/
private theorem pendingCalls {s b} (hl : G.live s b) (ds : List Decision)
    (hds : ∀ d ∈ ds, NoOutsidePipeActions d) : PendingCallAllowed (Ladder.trace P s ds).state tid := by
  induction ds generalizing s b with
  | nil => exact (G.facts hl).calls
  | cons d ds ih =>
    have step := G.step hl d (hds d (List.mem_cons_self ..))
    unfold Step at step
    cases h : LinuxUser.Engine.step P s d with
    | gap g => simp [h] at step
    | brokenInvariant w => simp [h] at step
    | reject =>
      simp only [Ladder.trace, h]
      exact (G.facts hl).calls
    | next s' ev =>
      simp only [h] at step
      obtain ⟨-, -, hn⟩ := step
      cases hx : (Ladder.exitStatus? ev).isSome with
      | true =>
        simp only [hx, ite_true] at hn
        simp only [Ladder.trace, h, hx, ite_true]
        exact hn.2.2
      | false =>
        simp only [hx, Bool.false_eq_true, ite_false] at hn
        obtain ⟨-, b', hl', -⟩ := hn
        simp only [Ladder.trace, h, hx, Bool.false_eq_true, ite_false]
        exact ih hl' (fun d' h' => hds d' (List.mem_cons_of_mem _ h'))

/-- **The call fact at the end of every passive prefix** (`PassiveOutsideList`): a call the task
    has issued and the kernel has not answered yet meets the completed-call rules. -/
theorem prefixPendingCalls : ∀ ds, PassiveOutsideList ds →
    PendingCallAllowed (Ladder.trace P initial ds).state tid := by
  obtain ⟨b, hb⟩ := G.start
  intro ds passive
  exact G.pendingCalls hb ds (passive_list passive)

theorem runs : Runs initial tid p := by
  obtain ⟨b, hb⟩ := G.start
  constructor
  · intro decisions n he
    obtain ⟨_, hl, _⟩ := (G.prefixFacts hb _ (passive_of_exhausted P initial
      (Ladder.decisionsBefore decisions n) he)).exhausted he
    exact G.advance hl
  · intro decisions hf hn passive
    obtain ⟨n, hcount⟩ := hf (b + 1)
    let ds := Ladder.decisionsBefore decisions n
    have h := G.prefixFacts hb ds (passive_before passive n)
    have he : (Ladder.trace P initial ds).ending = .exited := by
      cases e : (Ladder.trace P initial ds).ending with
      | gap g => exact (h.noGap g e).elim
      | brokenInvariant w => exact (h.sound w e).elim
      | rejected => exact (hn n e).elim
      | exhausted =>
        obtain ⟨k, _, hk⟩ := h.exhausted e
        change b + 1 ≤ Ladder.productive ds at hcount
        omega
      | exited => rfl
    exact ⟨n, he, h.stopped he, h.calls, fun i _ => (G.prefixFacts hb
      (Ladder.decisionsBefore decisions i) (passive_before passive i)).safe⟩

end EntryGame
end ProvableZdr.Llama2c.Composition
