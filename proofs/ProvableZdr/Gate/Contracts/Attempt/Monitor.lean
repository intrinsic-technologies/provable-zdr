import ProvableZdr.Gate.Contracts.Attempt.Session
import ProvableZdr.Spec.Gate.Observation

/-! An invariant of the request monitor `ProvableZdr.Spec.Gate.monitor` on every trace.

`Good q` holds of every recorded attempt. For the active attempt, `PhaseOk` relates the
recorded fields to the session phase. Monitor validity is not assumed: the observer records
each field only after the corresponding guard, so these facts hold for any edge list. -/
namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude

expose_eqn ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt as modifyAttempt_def
expose_eqn ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed as feed_def
expose_eqn ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep as requestStep_def
expose_eqn ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep as fileStep_def

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

def Good (q : Attempt) : Prop :=
  (q.emittedReply.isSome = true → q.child.isSome = true → Post q) ∧
    (q.emittedReply.isSome = true → q.child = none → q.releaseSleep = true ∧ q.parentFailed = true) ∧
    (∀ m, q.marker = some m → m.size ≤ 1) ∧ (q.cleanupKilled = true → q.cleanupNeeded = true) ∧
    (q.child = none → q.waited = none)

structure Weak (a : Monitor) : Prop where
  good : ∀ (j : Nat) (q : Attempt), a.attempts[j]? = some q → Good q
  active : ∀ j, a.active = some j → ∃ q, a.attempts[j]? = some q

structure MInv (a : Monitor) : Prop where
  good : ∀ (j : Nat) (q : Attempt), a.attempts[j]? = some q → Good q
  active : ∀ j, a.active = some j → ∃ q, a.attempts[j]? = some q ∧ PhaseOk a.session.phase q

theorem MInv.weak {a : Monitor} (h : MInv a) : Weak a :=
  ⟨h.good, fun j act => (h.active j act).imp fun _ x => x.1⟩

/-- The invariant reads only the attempts, the active index and the session. -/
theorem MInv.congr {a b : Monitor} (h : MInv a) (attempts : b.attempts = a.attempts)
    (active : b.active = a.active) (session : b.session = a.session) : MInv b := by
  refine ⟨?_, ?_⟩
  · intro j q pos; rw [attempts] at pos; exact h.good j q pos
  · intro j act; rw [active] at act; rw [attempts, session]; exact h.active j act

theorem Weak.congr {a b : Monitor} (h : Weak a) (attempts : b.attempts = a.attempts)
    (active : b.active = a.active) : Weak b := by
  refine ⟨?_, ?_⟩
  · intro j q pos; rw [attempts] at pos; exact h.good j q pos
  · intro j act; rw [active] at act; rw [attempts]; exact h.active j act

theorem empty_inv : MInv ({} : Monitor) := ⟨by simp, by simp⟩

/-! ### Updating the active attempt -/

theorem modifyAttempt_active (a : Monitor) (f : Attempt → Attempt) : (ModifyAttempt a f).active = a.active := by
  rw [modifyAttempt_def]; split <;> simp_all

theorem modifyAttempt_session (a : Monitor) (f : Attempt → Attempt) : (ModifyAttempt a f).session = a.session := by
  rw [modifyAttempt_def]; split <;> simp_all

theorem modifyAttempt_get (a : Monitor) (f : Attempt → Attempt) (j : Nat) :
    (ModifyAttempt a f).attempts[j]? = if a.active = some j then (a.attempts[j]?).map f else a.attempts[j]? := by
  rw [modifyAttempt_def]
  split
  · rename_i i act
    simp only [Array.getElem?_modify, act, Option.some.injEq]
  · simp_all

theorem MInv.modify {a : Monitor} {f : Attempt → Attempt} (h : MInv a)
    (ok : ∀ (j : Nat) (q : Attempt), a.active = some j → a.attempts[j]? = some q → Good q → PhaseOk a.session.phase q →
      Good (f q) ∧ PhaseOk a.session.phase (f q)) : MInv (ModifyAttempt a f) := by
  refine ⟨?_, ?_⟩
  · intro j q pos
    rw [modifyAttempt_get] at pos
    split at pos
    · rename_i act
      obtain ⟨old, found, rfl⟩ := Option.map_eq_some_iff.mp pos
      obtain ⟨q', pos', phase⟩ := h.active j act
      rw [found] at pos'; cases pos'
      exact (ok j old act found (h.good j old found) phase).1
    · exact h.good j q pos
  · intro j act
    rw [modifyAttempt_active] at act
    obtain ⟨q, found, phase⟩ := h.active j act
    refine ⟨f q, by rw [modifyAttempt_get]; simp [act, found], ?_⟩
    rw [modifyAttempt_session]
    exact (ok j q act found (h.good j q found) phase).2

theorem MInv.modifyWeak {a : Monitor} {f : Attempt → Attempt} (h : MInv a)
    (ok : ∀ (j : Nat) (q : Attempt), a.active = some j → a.attempts[j]? = some q → Good q → PhaseOk a.session.phase q →
      Good (f q)) : Weak (ModifyAttempt a f) := by
  refine ⟨?_, ?_⟩
  · intro j q pos
    rw [modifyAttempt_get] at pos
    split at pos
    · rename_i act
      obtain ⟨old, found, rfl⟩ := Option.map_eq_some_iff.mp pos
      obtain ⟨q', pos', phase⟩ := h.active j act
      rw [found] at pos'; cases pos'
      exact ok j old act found (h.good j old found) phase
    · exact h.good j q pos
  · intro j act
    rw [modifyAttempt_active] at act
    obtain ⟨q, found, _⟩ := h.active j act
    exact ⟨f q, by rw [modifyAttempt_get]; simp [act, found]⟩

/-- Every field the invariant mentions only grows, and the child and the emitted bytes are kept. -/
structure Mono (q q' : Attempt) : Prop where
  child : q'.child = q.child
  pipes : q.pipes.size ≤ q'.pipes.size
  inputClosed : q.inputClosed = true → q'.inputClosed = true
  killSleep : q.killSleep = true → q'.killSleep = true
  releaseSleep : q.releaseSleep = true → q'.releaseSleep = true
  drained : q.drained = true → q'.drained = true
  waited : q.waited.isSome = true → q'.waited.isSome = true
  waitedNew : q'.waited.isSome = true → q.waited.isSome = true ∨ q.child.isSome = true
  kill : q.kill.isSome = true → q'.kill = q.kill
  marker : q'.marker = q.marker ∨ (q.marker = none ∧ ∀ m, q'.marker = some m → m.size ≤ 1)
  cleanupNeeded : q'.cleanupNeeded = q.cleanupNeeded
  parentFailed : q'.parentFailed = q.parentFailed
  cleanupKilled : q'.cleanupKilled = true → q.cleanupKilled = true ∨ q.cleanupNeeded = true
  emitted : q'.emittedReply = q.emittedReply

theorem Mono.pre {q q'} (m : Mono q q') (h : Pre q) : Pre q' := ⟨Nat.le_trans h.1 m.pipes, m.inputClosed h.2⟩

theorem Mono.markerSome {q q'} (m : Mono q q') (h : q.marker.isSome = true) : q'.marker = q.marker := by
  rcases m.marker with same | ⟨none, _⟩
  · exact same
  · rw [none] at h; contradiction

theorem Mono.full {q q'} (m : Mono q q') (h : Full q) : Full q' := by
  obtain ⟨pre, ks, cn, w, d, mk, k⟩ := h
  refine ⟨m.pre pre, m.killSleep ks, m.cleanupNeeded.trans cn, m.waited w, m.drained d, ?_, ?_⟩
  · rw [m.markerSome mk]; exact mk
  · have some : q.kill.isSome = true := by rcases k with k | k <;> simp [k]
    rw [m.kill some]; exact k

theorem Mono.post {q q'} (m : Mono q q') (h : Post q) : Post q' := ⟨m.full h.1, m.releaseSleep h.2⟩

theorem Mono.good {q q'} (m : Mono q q') (h : Good q) : Good q' := by
  obtain ⟨post, none, marker, killed, waited⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e c
    rw [m.emitted] at e; rw [m.child] at c
    exact m.post (post e c)
  · intro e c
    rw [m.emitted] at e; rw [m.child] at c
    obtain ⟨r, p⟩ := none e c
    exact ⟨m.releaseSleep r, m.parentFailed.trans p⟩
  · intro x found
    rcases m.marker with same | ⟨_, fresh⟩
    · rw [same] at found; exact marker x found
    · exact fresh x found
  · intro k
    rcases m.cleanupKilled k with k | n
    · rw [m.cleanupNeeded]; exact killed k
    · rw [m.cleanupNeeded]; exact n
  · intro c
    rw [m.child] at c
    cases w : q'.waited with
    | none => rfl
    | some _ =>
      rcases m.waitedNew (by simp [w]) with old | some
      · simp [waited c] at old
      · simp [c] at some

theorem Mono.phaseOk {q q'} (m : Mono q q') {p : Phase} (h : PhaseOk p q) : PhaseOk p q' := by
  cases p <;> simp only [PhaseOk] at h ⊢
  all_goals first
    | exact h
    | exact ⟨m.child.trans h.1, m.cleanupNeeded.trans h.2.1, m.emitted.trans h.2.2⟩
    | exact ⟨m.pre h.1, m.cleanupNeeded.trans h.2.1, m.emitted.trans h.2.2⟩
    | exact ⟨m.child ▸ h.1, m.pre h.2.1, m.cleanupNeeded.trans h.2.2.1, m.emitted.trans h.2.2.2⟩
    | exact ⟨m.child ▸ h.1, m.pre h.2.1, m.killSleep h.2.2.1, m.cleanupNeeded.trans h.2.2.2.1,
        m.emitted.trans h.2.2.2.2⟩
    | exact ⟨h.1, m.emitted.trans h.2.1, fun c => m.full (h.2.2.1 (m.child ▸ c)),
        fun c => m.parentFailed.trans (h.2.2.2 (m.child ▸ c))⟩
    | exact ⟨h.1, h.2.1, fun c => m.post (h.2.2.1 (m.child ▸ c)),
        fun c => ⟨m.releaseSleep (h.2.2.2 (m.child ▸ c)).1, m.parentFailed.trans (h.2.2.2 (m.child ▸ c)).2⟩⟩

/-! ### Feeding an input to the session -/

theorem fresh_good (p : Nat) : Good ({beginAt := p} : Attempt) := by
  simp [Good]

/-- A newly accepted request becomes the active attempt, at index `attempts.size`. -/
theorem push_inv {a c : Monitor} {k : Keys} {i : Nat}
    (good : ∀ (j : Nat) (q : Attempt), a.attempts[j]? = some q → Good q)
    (attempts : c.attempts = a.attempts.push {beginAt := a.pos}) (active : c.active = some i)
    {s : Session} (phase : s.phase = .starting k i) (session : c.session = s) (size : i = a.attempts.size) :
    MInv c := by
  subst size
  refine ⟨?_, ?_⟩
  · intro j q pos
    rw [attempts] at pos
    simp only [Array.getElem?_push] at pos
    split at pos
    · cases pos; exact fresh_good _
    · exact good j q pos
  · intro j act
    rw [active] at act
    cases act
    refine ⟨{beginAt := a.pos}, by rw [attempts]; simp, ?_⟩
    rw [session, phase]
    simp [PhaseOk]

theorem finish_good {q : Attempt} (h : Good q) (p : Nat) : Good {q with finishAt := some p} := h

/-- Good attempts and no active attempt. -/
theorem MInv.of_idle {b : Monitor} (good : ∀ (j : Nat) (q : Attempt), b.attempts[j]? = some q → Good q)
    (idle : b.active = none) : MInv b :=
  ⟨good, fun j act => by rw [idle] at act; cases act⟩

theorem finished_good {a : Monitor} (h : ∀ (j : Nat) (q : Attempt), a.attempts[j]? = some q → Good q)
    (f : Attempt → Attempt) (hf : ∀ q, Good q → Good (f q)) :
    ∀ (j : Nat) (q : Attempt), (ModifyAttempt a f).attempts[j]? = some q → Good q := by
  intro j q pos
  rw [modifyAttempt_get] at pos
  split at pos
  · obtain ⟨old, found, rfl⟩ := Option.map_eq_some_iff.mp pos
    exact hf old (h j old found)
  · exact h j q pos

set_option maxHeartbeats 1000000 in
theorem MInv.feed {a : Monitor} {input : Input} (h : MInv a)
    (fits : ∀ (j : Nat) (q : Attempt), a.active = some j → a.attempts[j]? = some q →
      InputFits a.session.phase input q) :
    MInv (Feed a input) := by
  have base : (∀ f n c, a.session.phase = .sending f n → input ≠ .sent c) →
      MInv {a with session := step a.session input} := by
    intro notSent
    refine ⟨h.good, ?_⟩
    intro j act
    obtain ⟨q, found, phase⟩ := h.active j act
    have next := advance_phaseOk phase (fits j q act found) notSent
    refine ⟨q, found, ?_⟩
    show PhaseOk (step a.session input).phase q
    rw [step_eq_advance _ _ next.2]
    exact next.1
  have reply : ∀ f n c, a.session.phase = .sending f n → input = .sent c → a.active.isSome = true →
      f.kind = 0x82 := by
    intro f n c ph _ some
    obtain ⟨j, act⟩ := Option.isSome_iff_exists.mp some
    obtain ⟨q, _, phase⟩ := h.active j act
    rw [ph] at phase
    exact phase.1
  have goodFinish := finished_good (a := {a with session := step a.session input, sentBytes := 0}) h.good
    (fun q => {q with finishAt := some a.pos}) (fun q g => finish_good g a.pos)
  have idleOf : ∀ f n c, a.session.phase = .sending f n → input = .sent c → ¬f.kind = 0x82 →
      a.active = none := by
    intro f n c ph hi kind
    cases hact : a.active with
    | none => rfl
    | some j => exact absurd (reply f n c ph hi (by simp [hact])) kind
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals try (refine base ?n; case n => intro f n c hp hi; simp_all)
  all_goals try (refine (base ?n).congr rfl rfl rfl; case n => intro f n c hp hi; simp_all)
  all_goals try (apply push_inv h.good <;> first | rfl | assumption | (simp_all; done)
                 done)
  all_goals try (apply push_inv h.good <;> first | rfl | assumption | (show (ModifyAttempt _ _).session = _; rw [modifyAttempt_session]) | (simp_all; done)
                 done)
  all_goals try (exact MInv.of_idle goodFinish rfl)
  all_goals try (exact (MInv.of_idle goodFinish rfl).congr rfl rfl rfl)
  all_goals try (refine MInv.of_idle h.good ?i; case i => assumption)
  all_goals try (refine (MInv.of_idle h.good ?i).congr rfl rfl rfl; case i => assumption)
  all_goals try (refine MInv.of_idle h.good ?i
                 case i => exact Option.isNone_iff_eq_none.mp ‹a.active.isNone = true›)
  all_goals try (refine MInv.of_idle h.good ?i
                 case i =>
                   refine idleOf ?f ?n ?c ?ph rfl ?k
                   case ph => assumption
                   case k => simpa using ‹¬(_ == (130 : UInt8)) = true›)
  all_goals try (refine MInv.of_idle h.good ?i
                 case i =>
                   cases hact : a.active with
                   | none => rfl
                   | some j =>
                     exfalso
                     have k := reply _ _ _ ‹a.session.phase = _› rfl (by simp [hact])
                     simp_all)
  all_goals try (exfalso; simp_all; done)

theorem advance_fatal_phase (s : Session) :
    (Advance s .fatal).phase = .truncating ∨ (Advance s .fatal).phase = .retryTruncate ∨
      (Advance s .fatal).phase = .paused := by
  rw [advance_def]
  cases h : s.phase <;> simp only [h, pause_def, true_or, or_true]

theorem step_fatal_phase (s : Session) :
    (step s .fatal).phase = .truncating ∨ (step s .fatal).phase = .retryTruncate ∨
      (step s .fatal).phase = .paused := by
  have quiet : Reading (Advance s .fatal).phase = false := by
    rcases advance_fatal_phase s with h | h | h <;> rw [h] <;> simp [reading_def]
  rw [step_eq_advance _ _ quiet]
  exact advance_fatal_phase s

theorem Weak.feed_fatal {a : Monitor} (h : Weak a) : MInv (Feed a .fatal) := by
  have term := step_fatal_phase a.session
  have base : MInv {a with session := step a.session .fatal} := by
    refine ⟨h.good, fun j act => ?_⟩
    obtain ⟨q, found⟩ := h.active j act
    refine ⟨q, found, ?_⟩
    show PhaseOk (step a.session .fatal).phase q
    rcases term with t | t | t <;> rw [t] <;> trivial
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact base
    | exact base.congr rfl rfl rfl
    | (exfalso; simp_all)

/-- Inputs whose session transition needs no recorded attempt fact. -/
def Harmless : Input → Prop
  | .startTime _ | .prepareFailed _ | .forkResult _ | .wake _ | .engine .. => False
  | _ => True

theorem MInv.feed_harmless {a : Monitor} {input : Input} (h : MInv a) (harmless : Harmless input) :
    MInv (Feed a input) :=
  h.feed fun _ _ _ _ => by cases input <;> simp only [Harmless] at harmless <;> cases a.session.phase <;> trivial

/-! ### Loops and transport bytes -/

theorem inv_forIn {P : Monitor → Prop} {α : Type} (L : List α) (init : Monitor) (body : α → Monitor → Id (ForInStep Monitor))
    (h0 : P init) (hb : ∀ x b, P b → P (ForInStep.value (body x b))) : P (forIn L init body) := by
  induction L generalizing init with
  | nil => rw [List.forIn_nil]; exact h0
  | cons x xs ih =>
    rw [List.forIn_cons]
    have hx := hb x init h0
    revert hx
    generalize body x init = r
    intro hx
    cases r with
    | done b => exact hx
    | yield b => exact ih b hx

theorem MInv.acceptBytes {a : Monitor} (h : MInv a) (bs : ByteArray) : MInv (acceptBytes a bs) := by
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals try (exact h.congr rfl rfl rfl)
  all_goals try (refine MInv.modify (MInv.congr h rfl rfl rfl) ?_
                 intro j q' _ _ good phase
                 rw [‹a.session.phase = _›] at phase ⊢
                 simp only [PhaseOk] at phase ⊢
                 exact ⟨⟨fun _ c => phase.2.2.1 c, fun _ c => phase.2.2.2 c, good.2.2⟩, phase⟩)

end ProvableZdr.Gate.Contracts.Attempt
