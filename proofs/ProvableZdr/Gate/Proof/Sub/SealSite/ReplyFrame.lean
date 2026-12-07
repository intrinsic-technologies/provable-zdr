import ProvableZdr.Gate.Contracts.Reply.ObserveShape
import ProvableZdr.Gate.Contracts.Reply.SessionStage

/-! The frame a request attempt emits is the session's seal of what the monitor recorded.

The reference session seals a reply once, when the attempt's collection ends: at the end of the
engine's output, or when the parent fails before a child exists. From then on the monitor's record
of the attempt (wait status, exec-status byte, output) is the plaintext of that frame, and
`Seal` carries this for one attempt index to the bytes the monitor records as emitted.

The record's fields are guarded by the monitor itself, except the wait status: a second wait4
that returns the same child would overwrite it. The step lemma takes that case as a hypothesis
(`once`). -/
namespace ProvableZdr.Gate.Proof.Sub.SealSite.ReplyFrame
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Gate.Contracts.Reply (cls Cls ClsStep advance_cls feed_eff)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-! ### The session step from an attempt phase -/

/-- The phases the session can be in while an attempt is active. -/
def AttPhase : Phase → Prop
  | .starting .. | .forking .. | .waitingToKill .. | .collecting .. | .waitingToReply ..
  | .truncating | .retryTruncate | .paused => True
  | .sending f _ => f.kind = 0x82
  | _ => False

theorem attPhase_of_ok {p : Phase} {q : Attempt} (h : PhaseOk p q) : AttPhase p := by
  cases p <;> simp only [PhaseOk] at h <;> first | trivial | exact h.1

/-- The frame the session seals when this input ends an attempt's collection. -/
def sealedBy (input : Input) (keys : Keys) (i : Nat) : Option Frame :=
  match input with
  | .engine st m out => sealRep keys i (frameOf (observedEnding st m) out)
  | .prepareFailed _ => sealRep keys i (frameOf .notStarted .empty)
  | .forkResult ok => if ok then none else sealRep keys i (frameOf .notStarted .empty)
  | _ => none

/-- One session step from an attempt phase does not read the stream; a frame in flight was
sealed before the release sleep; and a sealed frame comes from this input's collection end. -/
def AdvOk (s : Session) (input : Input) (p : Phase) : Prop :=
  Reading p = false ∧
  (∀ f next, p = .sending f next →
    s.phase = .sending f next ∨ ∃ keys i r now, s.phase = .waitingToReply keys i r f ∧ input = .wake now) ∧
  (∀ keys i r f, p = .waitingToReply keys i r f →
    s.phase = .waitingToReply keys i r f ∨ (cls s.phase = .serving keys i ∧ sealedBy input keys i = some f))

section
variable {s : Session} {input : Input}

macro "advAtt " h:ident : tactic => `(tactic| (
  simp only [pause_def, emit_def, sendFrame_def, sealBeforeSleep_def, noChild_def, parentFailurePlan, $h:ident]
  all_goals (repeat' split)
  all_goals (refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all [reading_def, cls, sealedBy] <;> done)))

theorem att_starting {keys i} (h : s.phase = .starting keys i) : AdvOk s input (Advance s input).phase := by
  cases input
  case startTime t =>
    cases hd : requestDeadlines t s.lifetimeMs with
    | none => rw [advance_start_none h hd]; clear hd; advAtt h
    | some p =>
      obtain ⟨x, y⟩ := p
      rw [advance_start_some h hd]; clear hd; advAtt h
  case prepareFailed t =>
    cases hd : requestDeadlines t s.lifetimeMs with
    | none => rw [advance_prepare_none h hd]; clear hd; advAtt h
    | some p =>
      obtain ⟨x, y⟩ := p
      rw [advance_prepare_some h hd]; clear hd; advAtt h
  all_goals (rw [advance_def, h]; advAtt h)

theorem att_forking {keys i x y} (h : s.phase = .forking keys i x y) : AdvOk s input (Advance s input).phase := by
  rw [advance_def, h]
  cases input
  case forkResult ok => cases ok <;> advAtt h
  all_goals advAtt h

theorem att_waitingToKill {keys i x y} (h : s.phase = .waitingToKill keys i x y) :
    AdvOk s input (Advance s input).phase := by
  rw [advance_def, h]; cases input <;> advAtt h

theorem att_collecting {keys i y} (h : s.phase = .collecting keys i y) : AdvOk s input (Advance s input).phase := by
  rw [advance_def, h]; cases input <;> advAtt h

theorem att_waitingToReply {keys i y f} (h : s.phase = .waitingToReply keys i y f) :
    AdvOk s input (Advance s input).phase := by
  rw [advance_def, h]; cases input <;> advAtt h

theorem att_sending {f next} (h : s.phase = .sending f next) (notSent : ∀ c, input ≠ .sent c) :
    AdvOk s input (Advance s input).phase := by
  rw [advance_def, h]
  cases input
  case sent c => exact (notSent c rfl).elim
  all_goals advAtt h

theorem att_terminal (h : s.phase = .truncating ∨ s.phase = .retryTruncate ∨ s.phase = .paused) :
    AdvOk s input (Advance s input).phase := by
  rw [advance_def]
  rcases h with h | h | h <;> rw [h] <;> cases input
  case inl.truncateResult r => cases r <;> advAtt h
  all_goals advAtt h

end

theorem advance_att {s : Session} {input : Input} (att : AttPhase s.phase)
    (notSent : ∀ f n c, s.phase = .sending f n → input ≠ .sent c) : AdvOk s input (Advance s input).phase := by
  cases h : s.phase <;> rw [h] at att
  case starting => exact att_starting h
  case forking => exact att_forking h
  case waitingToKill => exact att_waitingToKill h
  case collecting => exact att_collecting h
  case waitingToReply => exact att_waitingToReply h
  case sending f n => exact att_sending h (fun c => notSent f n c h)
  case truncating => exact att_terminal (.inl h)
  case retryTruncate => exact att_terminal (.inr (.inl h))
  case paused => exact att_terminal (.inr (.inr h))
  all_goals exact att.elim

theorem serving_of_step {c : Cls} {keys : Keys} {i : Nat} (h : ClsStep c (.serving keys i)) :
    c = .serving keys i := by
  cases h; rfl

/-! ### The record a sealed frame is read from -/

/-- The ending the reply reports: the body of `replyEnding`. -/
def ending (q : Attempt) : Ending :=
  match q.waited with
  | none => .notStarted
  | some st => observedEnding st (q.marker.bind (fun bs => bs[0]?))

/-- The record can no longer change where the frame reads it: no child was forked and none was
waited for, or the output is drained (which the monitor allows only after the status and the
exec-status byte are recorded). -/
def Fixed (q : Attempt) : Prop :=
  (q.child = none ∧ q.waited = none) ∨ (q.drained = true ∧ q.marker.isSome = true ∧ q.waited.isSome = true)

/-- `f` is the session's seal, under `keys` at index `j`, of what attempt `q` records. -/
structure Frozen (keys : Keys) (j : Nat) (q : Attempt) (f : Frame) : Prop where
  sealed : sealRep keys j (frameOf (ending q) q.output) = some f
  fixed : Fixed q

/-- The fields the sealed frame is read from. -/
structure Same (q q' : Attempt) : Prop where
  waited : q'.waited = q.waited
  marker : q'.marker = q.marker
  output : q'.output = q.output
  child : q'.child = q.child
  drained : q.drained = true → q'.drained = true

theorem Same.refl (q : Attempt) : Same q q := ⟨rfl, rfl, rfl, rfl, fun d => d⟩

theorem Frozen.same {keys : Keys} {j : Nat} {q q' : Attempt} {f : Frame} (h : Frozen keys j q f)
    (s : Same q q') : Frozen keys j q' f := by
  obtain ⟨sealed, fixed⟩ := h
  refine ⟨?_, ?_⟩
  · unfold ending at sealed ⊢
    rw [s.waited, s.marker, s.output]
    exact sealed
  · rcases fixed with ⟨c, w⟩ | ⟨d, m, w⟩
    · exact .inl ⟨s.child.trans c, s.waited.trans w⟩
    · exact .inr ⟨s.drained d, by rw [s.marker]; exact m, by rw [s.waited]; exact w⟩

theorem frameOf_notStarted (out : ByteArray) : frameOf .notStarted out = frameOf .notStarted .empty := by
  simp only [frameOf, show (Ending.notStarted == Ending.notStarted) = true from rfl, ite_true]

/-- What the monitor has recorded when it feeds an input that ends the collection. -/
def Fresh : Input → Attempt → Prop
  | .engine st m out, q =>
    q.waited = some st ∧ (∃ mk, q.marker = some mk ∧ m = mk[0]?) ∧ q.output = out ∧ q.drained = true
  | .prepareFailed _, q => q.child = none ∧ q.waited = none
  | .forkResult ok, q => ok = false → q.child = none ∧ q.waited = none
  | _, _ => True

theorem Frozen.fresh {input : Input} {keys : Keys} {i : Nat} {q : Attempt} {f : Frame}
    (fresh : Fresh input q) (sealed : sealedBy input keys i = some f) : Frozen keys i q f := by
  cases input
  case engine st m out =>
    obtain ⟨w, ⟨mk, hm, rfl⟩, rfl, d⟩ := fresh
    refine ⟨?_, .inr ⟨d, by simp [hm], by simp [w]⟩⟩
    simp only [ending, w, hm, Option.bind_some]
    exact sealed
  case prepareFailed t =>
    obtain ⟨c, w⟩ := fresh
    refine ⟨?_, .inl ⟨c, w⟩⟩
    simp only [ending, w]
    rw [frameOf_notStarted]
    exact sealed
  case forkResult ok =>
    cases ok
    · obtain ⟨c, w⟩ := fresh rfl
      refine ⟨?_, .inl ⟨c, w⟩⟩
      simp only [ending, w]
      rw [frameOf_notStarted]
      exact sealed
    · simp [sealedBy] at sealed
  all_goals simp [sealedBy] at sealed

/-! ### What one `feed` does to the attempts -/

/-- A feed pushes a new attempt at a STARTING phase and makes it the active one; otherwise every
attempt keeps its record and the active index is kept or cleared. The index is kept across the
completion of a write only for a frame other than a reply. -/
def FeedAtt (a : Monitor) (input : Input) (x : Monitor) : Prop :=
  (∃ keys, (step a.session input).phase = .starting keys a.attempts.size ∧
      x.active = some a.attempts.size ∧ x.attempts = a.attempts.push {beginAt := a.pos}) ∨
  ((x.active = none ∨
      (x.active = a.active ∧ ∀ f n c, a.session.phase = .sending f n → input = .sent c → f.kind ≠ 0x82)) ∧
    ∀ (j : Nat) (q' : Attempt), x.attempts[j]? = some q' →
      ∃ q, a.attempts[j]? = some q ∧ Same q q' ∧ q'.emittedReply = q.emittedReply)

theorem feedAtt_keep {a x : Monitor} {input : Input} (att : x.attempts = a.attempts) (act : x.active = a.active)
    (quiet : ∀ f n c, a.session.phase = .sending f n → input = .sent c → f.kind ≠ 0x82) : FeedAtt a input x :=
  Or.inr ⟨.inr ⟨act, quiet⟩, fun _ q' h => ⟨q', att ▸ h, Same.refl q', rfl⟩⟩

theorem feedAtt_finish {a b x : Monitor} {input : Input} {p : Nat}
    (att : x.attempts = (ModifyAttempt b fun q => {q with finishAt := some p}).attempts)
    (batt : b.attempts = a.attempts) (act : x.active = none) : FeedAtt a input x := by
  refine Or.inr ⟨.inl act, fun j q' h => ?_⟩
  rw [att, modifyAttempt_get, batt] at h
  split at h
  · obtain ⟨q, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨q, found, ⟨rfl, rfl, rfl, rfl, fun d => d⟩, rfl⟩
  · exact ⟨q', h, Same.refl q', rfl⟩

theorem feedAtt_push {a x : Monitor} {input : Input} {keys : Keys} {i : Nat}
    (ph : (step a.session input).phase = .starting keys i) (hi : i = a.attempts.size)
    (act : x.active = some i) (att : x.attempts = a.attempts.push {beginAt := a.pos}) : FeedAtt a input x := by
  subst hi
  exact Or.inl ⟨keys, ph, act, att⟩

theorem feed_att (a : Monitor) (input : Input) : FeedAtt a input (Feed a input) := by
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact feedAtt_push ‹_› (by simp_all) rfl rfl
    | exact feedAtt_finish rfl rfl rfl
    | exact feedAtt_keep rfl rfl (by intro f n c hp hi; simp_all)
    | exact feedAtt_keep rfl (modifyAttempt_active _ _) (by intro f n c hp hi; simp_all)
    | skip
  all_goals fail "leaf"

/-! ### The invariant for one attempt index -/

/-- For the attempt at index `t`: the emitted frame, a frame in flight and a frame waiting for its
release time are the seal of the attempt's record, under keys that satisfy `G` once the frame
leaves the wait. While the attempt is active the session serves its index. -/
structure Seal (G : Keys → Prop) (t : Nat) (a : Monitor) : Prop where
  emitted : ∀ (q : Attempt) (f : Frame) (bytes : ByteArray), a.attempts[t]? = some q →
    q.emittedReply = some (f, bytes) → ∃ keys, G keys ∧ Frozen keys t q f
  sending : ∀ (q : Attempt) (f : Frame) (next : Phase), a.active = some t → a.attempts[t]? = some q →
    a.session.phase = .sending f next → ∃ keys, G keys ∧ Frozen keys t q f
  waiting : ∀ (q : Attempt) (keys : Keys) (i r : Nat) (f : Frame), a.active = some t →
    a.attempts[t]? = some q → a.session.phase = .waitingToReply keys i r f → Frozen keys t q f
  index : ∀ (keys : Keys) (i : Nat), a.active = some t → cls a.session.phase = .serving keys i → i = t

/-- The keys of a frame that waits for its release time satisfy `G`. -/
def Keyed (G : Keys → Prop) (t : Nat) (a : Monitor) : Prop :=
  ∀ (keys : Keys) (i r : Nat) (f : Frame), a.active = some t →
    a.session.phase = .waitingToReply keys i r f → G keys

variable {G : Keys → Prop} {t : Nat}

theorem Seal.congr {a b : Monitor} (h : Seal G t a) (attempts : b.attempts = a.attempts)
    (active : b.active = a.active) (session : b.session = a.session) : Seal G t b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q f bytes found em
    rw [attempts] at found
    exact h.emitted q f bytes found em
  · intro q f next act found ph
    rw [attempts] at found; rw [active] at act; rw [session] at ph
    exact h.sending q f next act found ph
  · intro q keys i r f act found ph
    rw [attempts] at found; rw [active] at act; rw [session] at ph
    exact h.waiting q keys i r f act found ph
  · intro keys i act c
    rw [active] at act; rw [session] at c
    exact h.index keys i act c

theorem empty_seal : Seal G t ({} : Monitor) := ⟨by simp, by simp, by simp, by simp⟩

theorem att_of_inv {a : Monitor} (h : MInv a) {j : Nat} (act : a.active = some j) : AttPhase a.session.phase := by
  obtain ⟨q, _, p⟩ := h.active j act
  exact attPhase_of_ok p

/-- One `feed`. A wake needs the keys of the waiting frame; an input that ends the collection
needs the record it was computed from. -/
theorem Seal.feed {a : Monitor} {input : Input} (h : Seal G t a)
    (att : a.active = some t → AttPhase a.session.phase)
    (keyed : (∃ now, input = .wake now) → Keyed G t a)
    (fresh : ∀ q, a.active = some t → a.attempts[t]? = some q → Fresh input q) : Seal G t (Feed a input) := by
  have sess := (feed_eff a input).1
  rcases feed_att a input with ⟨keys, ph, act, atts⟩ | ⟨act, atts⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro q f bytes found em
      rw [atts, Array.getElem?_push] at found
      split at found
      · cases found; simp at em
      · exact h.emitted q f bytes found em
    · intro q f next _ _ p; rw [sess, ph] at p; cases p
    · intro q keys' i r f _ _ p; rw [sess, ph] at p; cases p
    · intro keys' i act' c
      rw [sess, ph] at c
      rw [act] at act'
      simp only [cls, Cls.serving.injEq] at c
      exact c.2.symm.trans (Option.some.inj act')
  · have emitted : ∀ (q : Attempt) (f : Frame) (bytes : ByteArray), (Feed a input).attempts[t]? = some q →
        q.emittedReply = some (f, bytes) → ∃ keys, G keys ∧ Frozen keys t q f := by
      intro q' f bytes found em
      obtain ⟨q, fq, same, eq⟩ := atts t q' found
      obtain ⟨keys, g, fr⟩ := h.emitted q f bytes fq (eq ▸ em)
      exact ⟨keys, g, fr.same same⟩
    rcases act with none | ⟨same, quiet⟩
    · refine ⟨emitted, ?_, ?_, ?_⟩
      · intro q f next act; rw [none] at act; cases act
      · intro q keys i r f act; rw [none] at act; cases act
      · intro keys i act; rw [none] at act; cases act
    · by_cases at_ : a.active = some t
      · have ap := att at_
        have notSent : ∀ f n c, a.session.phase = .sending f n → input ≠ .sent c := by
          intro f n c p i
          rw [p] at ap
          exact quiet f n c p i ap
        obtain ⟨quietR, snd, wt⟩ := advance_att ap notSent
        have st : step a.session input = Advance a.session input := step_eq_advance _ _ quietR
        refine ⟨emitted, ?_, ?_, ?_⟩
        · intro q' f next _ found p
          obtain ⟨q, fq, sm, _⟩ := atts t q' found
          rw [sess, st] at p
          rcases snd f next p with old | ⟨keys, i, r, now, old, wk⟩
          · obtain ⟨keys, g, fr⟩ := h.sending q f next at_ fq old
            exact ⟨keys, g, fr.same sm⟩
          · exact ⟨keys, keyed ⟨now, wk⟩ keys i r f at_ old, (h.waiting q keys i r f at_ fq old).same sm⟩
        · intro q' keys i r f _ found p
          obtain ⟨q, fq, sm, _⟩ := atts t q' found
          rw [sess, st] at p
          rcases wt keys i r f p with old | ⟨c, sealed⟩
          · exact (h.waiting q keys i r f at_ fq old).same sm
          · have it := h.index keys i at_ c
            rw [it] at sealed
            exact (Frozen.fresh (fresh q at_ fq) sealed).same sm
        · intro keys i _ c
          rw [sess, st] at c
          have stepc := advance_cls a.session input
          rw [c] at stepc
          exact h.index keys i at_ (serving_of_step stepc)
      · refine ⟨emitted, ?_, ?_, ?_⟩
        · intro q f next act; rw [same] at act; exact absurd act at_
        · intro q keys i r f act; rw [same] at act; exact absurd act at_
        · intro keys i act; rw [same] at act; exact absurd act at_

/-- Bytes of the frame in flight are recorded as emitted. -/
theorem Seal.emit {b : Monitor} (h : Seal G t b) {frame : Frame} {next : Phase}
    {bytes : ByteArray} (ph : b.session.phase = .sending frame next) :
    Seal G t (ModifyAttempt b fun x => {x with emittedReply := some (frame, bytes)}) := by
  have get : ∀ q', (ModifyAttempt b fun x => {x with emittedReply := some (frame, bytes)}).attempts[t]? = some q' →
      (b.active = some t ∧ ∃ q, b.attempts[t]? = some q ∧ q' = {q with emittedReply := some (frame, bytes)}) ∨
      (b.active ≠ some t ∧ b.attempts[t]? = some q') := by
    intro q' fq
    rw [modifyAttempt_get] at fq
    split at fq
    · rename_i act
      obtain ⟨q, found, rfl⟩ := Option.map_eq_some_iff.mp fq
      exact .inl ⟨act, q, found, rfl⟩
    · rename_i act
      exact .inr ⟨act, fq⟩
  have same : ∀ q : Attempt, Same q {q with emittedReply := some (frame, bytes)} :=
    fun q => ⟨rfl, rfl, rfl, rfl, fun d => d⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q' f bs fq em
    rcases get q' fq with ⟨act, q, found, rfl⟩ | ⟨_, found⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at em
      obtain ⟨keys, g, fr⟩ := h.sending q frame next act found ph
      exact ⟨keys, g, em.1 ▸ fr.same (same q)⟩
    · exact h.emitted q' f bs found em
  · intro q' f nx act fq p
    rw [modifyAttempt_active] at act
    rw [modifyAttempt_session] at p
    rcases get q' fq with ⟨_, q, found, rfl⟩ | ⟨na, _⟩
    · obtain ⟨keys, g, fr⟩ := h.sending q f nx act found p
      exact ⟨keys, g, fr.same (same q)⟩
    · exact absurd act na
  · intro q' keys i r f act fq p
    rw [modifyAttempt_active] at act
    rw [modifyAttempt_session] at p
    rcases get q' fq with ⟨_, q, found, rfl⟩ | ⟨na, _⟩
    · exact (h.waiting q keys i r f act found p).same (same q)
    · exact absurd act na
  · intro keys i act c
    rw [modifyAttempt_active] at act
    rw [modifyAttempt_session] at c
    exact h.index keys i act c

theorem Seal.accept {a : Monitor} (h : Seal G t a) (bs : ByteArray) : Seal G t (acceptBytes a bs) := by
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact h.congr rfl rfl rfl
    | (refine Seal.emit ?_ ‹_›
       exact h.congr rfl rfl rfl)

theorem accept_shape (b : Monitor) (bs : ByteArray) :
    (acceptBytes b bs).session = b.session ∧ (acceptBytes b bs).active = b.active ∧
    ∀ (j : Nat) (q' : Attempt), (acceptBytes b bs).attempts[j]? = some q' →
      ∃ q, b.attempts[j]? = some q ∧ Same q q' := by
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals (refine ⟨?_, ?_, fun j q' h => ?_⟩)
  all_goals first
    | rfl
    | exact modifyAttempt_session _ _
    | exact modifyAttempt_active _ _
    | exact ⟨q', h, Same.refl q'⟩
    | (have h' : (ModifyAttempt _ _).attempts[j]? = some q' := h
       rw [modifyAttempt_get] at h'
       split at h'
       · obtain ⟨q, found, rfl⟩ := Option.map_eq_some_iff.mp h'
         exact ⟨q, found, ⟨rfl, rfl, rfl, rfl, fun d => d⟩⟩
       · exact ⟨q', h', Same.refl q'⟩)

/-! ### A change of the active attempt's record -/

/-- The attempt's reply frame is already decided: bytes of it were emitted, or the session holds it. -/
def Det (a : Monitor) (q : Attempt) : Prop :=
  q.emittedReply.isSome = true ∨ (∃ f next, a.session.phase = .sending f next) ∨
    ∃ keys i r f, a.session.phase = .waitingToReply keys i r f

/-- A change of the record that a decided frame survives. -/
def Keep (t : Nat) (a : Monitor) (q q' : Attempt) : Prop :=
  q'.emittedReply = q.emittedReply ∧ (Det a q → ∀ keys f, Frozen keys t q f → Frozen keys t q' f)

theorem keep_same {a : Monitor} {q q' : Attempt} (s : Same q q') (em : q'.emittedReply = q.emittedReply) :
    Keep t a q q' :=
  ⟨em, fun _ _ _ fr => fr.same s⟩

theorem keep_early {a : Monitor} {q q' : Attempt} (em : q'.emittedReply = q.emittedReply)
    (none : q.emittedReply = none)
    (early : ¬((∃ f next, a.session.phase = .sending f next) ∨
      ∃ keys i r f, a.session.phase = .waitingToReply keys i r f)) : Keep t a q q' := by
  refine ⟨em, fun det => ?_⟩
  rcases det with e | l
  · simp [none] at e
  · exact absurd l early

theorem keep_unfixed {a : Monitor} {q q' : Attempt} (em : q'.emittedReply = q.emittedReply) (bad : ¬Fixed q) :
    Keep t a q q' :=
  ⟨em, fun _ _ _ fr => absurd fr.fixed bad⟩

theorem Seal.modify_at {a : Monitor} {g : Attempt → Attempt} {i : Nat} {q : Attempt} (h : Seal G t a)
    (act : a.active = some i) (found : a.attempts[i]? = some q) (keep : i = t → Keep t a q (g q)) :
    Seal G t (ModifyAttempt a g) := by
  have get : ∀ q', (ModifyAttempt a g).attempts[t]? = some q' →
      (i = t ∧ q' = g q) ∨ (i ≠ t ∧ a.attempts[t]? = some q') := by
    intro q' fq
    rw [modifyAttempt_get, act] at fq
    by_cases it : i = t
    · subst it
      simp only [↓reduceIte, found, Option.map_some, Option.some.injEq] at fq
      exact .inl ⟨rfl, fq.symm⟩
    · simp only [Option.some.injEq, it, ↓reduceIte] at fq
      exact .inr ⟨it, fq⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q' f bytes fq em
    rcases get q' fq with ⟨it, rfl⟩ | ⟨_, fa⟩
    · subst it
      obtain ⟨eq, fz⟩ := keep rfl
      rw [eq] at em
      obtain ⟨keys, gk, fr⟩ := h.emitted q f bytes found em
      exact ⟨keys, gk, fz (.inl (by simp [em])) keys f fr⟩
    · exact h.emitted q' f bytes fa em
  · intro q' f next act' fq p
    rw [modifyAttempt_active] at act'
    rw [modifyAttempt_session] at p
    rcases get q' fq with ⟨it, rfl⟩ | ⟨ne, _⟩
    · subst it
      obtain ⟨keys, gk, fr⟩ := h.sending q f next act found p
      exact ⟨keys, gk, (keep rfl).2 (.inr (.inl ⟨f, next, p⟩)) keys f fr⟩
    · exact absurd (Option.some.inj (act.symm.trans act')) ne
  · intro q' keys j r f act' fq p
    rw [modifyAttempt_active] at act'
    rw [modifyAttempt_session] at p
    rcases get q' fq with ⟨it, rfl⟩ | ⟨ne, _⟩
    · subst it
      exact (keep rfl).2 (.inr (.inr ⟨keys, j, r, f, p⟩)) keys f (h.waiting q keys j r f act found p)
    · exact absurd (Option.some.inj (act.symm.trans act')) ne
  · intro keys j act' c
    rw [modifyAttempt_active] at act'
    rw [modifyAttempt_session] at c
    exact h.index keys j act' c

theorem Seal.feed_at {a : Monitor} {input : Input} (h : Seal G t a) (att : AttPhase a.session.phase)
    (keyed : (∃ now, input = .wake now) → Keyed G t a)
    (fresh : ∀ q, a.active = some t → a.attempts[t]? = some q → Fresh input q) : Seal G t (Feed a input) :=
  h.feed (fun _ => att) keyed fresh

theorem Seal.feed_modified {a : Monitor} {g : Attempt → Attempt} {i : Nat} {q : Attempt} {input : Input}
    (h : Seal G t a) (att : AttPhase a.session.phase) (act : a.active = some i)
    (found : a.attempts[i]? = some q) (keep : i = t → Keep t a q (g q))
    (keyed : (∃ now, input = .wake now) → Keyed G t a) (fresh : i = t → Fresh input (g q)) :
    Seal G t (Feed (ModifyAttempt a g) input) := by
  refine (h.modify_at act found keep).feed ?_ ?_ ?_
  · intro _; rw [modifyAttempt_session]; exact att
  · intro wk keys j r f act' p
    rw [modifyAttempt_active] at act'
    rw [modifyAttempt_session] at p
    exact keyed wk keys j r f act' p
  · intro q' act' fq
    rw [modifyAttempt_active, act] at act'
    have it := Option.some.inj act'
    subst it
    rw [modifyAttempt_get, act] at fq
    simp only [↓reduceIte, found, Option.map_some, Option.some.injEq] at fq
    subst fq
    exact fresh rfl

/-! ### One request step -/

set_option maxHeartbeats 4000000 in
/-- One request step. `once`: a wait4 that returns the recorded child does not happen again once
the attempt's wait status is recorded. -/
theorem Seal.requestStep {a : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int} {i : Nat}
    (h : Seal G t a) (minv : MInv a) (keyed : Keyed G t a) (act : a.active = some i)
    (found : a.attempts[i]? = some q)
    (once : i = t → q.waited.isSome = true → ∀ tid, q.child = some tid → c.nr = 61 → n = Int.ofNat tid.val →
      c.args.arg1 = BitVec.ofNat 64 tid.val → c.args.arg3 = 0 → False) :
    Seal G t (RequestStep a q e c n) := by
  obtain ⟨q0, found0, phase⟩ := minv.active i act
  rw [found] at found0
  cases found0
  have good := minv.good i q found
  have att : AttPhase a.session.phase := attPhase_of_ok phase
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact h
    | exact h.congr rfl rfl rfl
    | exact h.feed_at att (fun _ => keyed) (fun _ _ _ => trivial)
    | exact h.modify_at act found (fun _ => keep_same ⟨rfl, rfl, rfl, rfl, fun d => d⟩ rfl)
    | exact h.feed_modified att act found (fun _ => keep_same ⟨rfl, rfl, rfl, rfl, fun d => d⟩ rfl)
        (fun _ => keyed) (fun _ => trivial)
    | exact h.feed_modified att act found (fun _ => keep_same ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩ rfl)
        (fun _ => keyed) (fun _ => ⟨‹_›, ⟨_, ‹_›, rfl⟩, rfl, rfl⟩)
    | (refine h.feed_modified att act found (fun _ => keep_same ⟨rfl, rfl, rfl, rfl, fun d => d⟩ rfl)
        (fun _ => keyed) (fun _ => ?_)
       rw [‹a.session.phase = _›] at phase
       simp only [PhaseOk] at phase
       exact ⟨phase.1, good.2.2.2.2 phase.1⟩)
    | (refine h.feed_modified att act found (fun _ => keep_early rfl ?_ ?_) (fun _ => keyed) (fun _ ok => ?_)
       · rw [‹a.session.phase = _›] at phase
         simp only [PhaseOk] at phase
         exact phase.2.2
       · rw [‹a.session.phase = _›]
         rintro (⟨_, _, ⟨⟩⟩ | ⟨_, _, _, _, ⟨⟩⟩)
       · have c0 := child_none_of ‹_›
         exact ⟨by simp_all, good.2.2.2.2 c0⟩)
    | (show Seal G t (Feed _ .fatal)
       refine Seal.feed (Seal.congr (h.modify_at act found
         (fun _ => keep_same ⟨rfl, rfl, rfl, rfl, fun d => d⟩ rfl)) rfl rfl rfl) (fun _ => ?_) (fun w => ?_)
         (fun _ _ _ => trivial)
       · show AttPhase (ModifyAttempt a _).session.phase
         rw [modifyAttempt_session]
         exact att
       · obtain ⟨_, w⟩ := w
         cases w)
    | exact h.modify_at act found (fun _ => keep_unfixed rfl (by rintro (⟨_, _⟩ | ⟨_, _, _⟩) <;> simp_all))
    | (refine h.modify_at act found (fun it => keep_unfixed rfl ?_)
       rintro (⟨c0, _⟩ | ⟨_, _, w0⟩)
       · simp_all
       · obtain ⟨hn, h1, h3⟩ := wait_args ‹_›
         exact once it w0 _ ‹_› ‹_› hn h1 h3)
    | skip
  all_goals fail "leaf"

theorem Seal.fileStep {a : Monitor} {e : Edge} {c : Call} {n : Int} (h : Seal G t a)
    (att : a.active = some t → AttPhase a.session.phase) : Seal G t (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact h
    | exact h.congr rfl rfl rfl
    | exact Seal.feed h att (by rintro ⟨_, ⟨⟩⟩) (fun _ _ _ => trivial)
    | exact Seal.feed (Seal.congr h rfl rfl rfl) att (by rintro ⟨_, ⟨⟩⟩) (fun _ _ _ => trivial)
    | skip
  all_goals fail "leaf"

/-! ### One edge -/

/-- The invariant together with the attempt invariant it reads the phase from. -/
structure SI (G : Keys → Prop) (t : Nat) (a : Monitor) : Prop where
  holds : Seal G t a
  minv : MInv a

theorem SI.congr {a b : Monitor} (h : SI G t a) (attempts : b.attempts = a.attempts)
    (active : b.active = a.active) (session : b.session = a.session) : SI G t b :=
  ⟨h.holds.congr attempts active session, h.minv.congr attempts active session⟩

theorem fresh_of_harmless {input : Input} (hm : Harmless input) (q : Attempt) : Fresh input q := by
  cases input <;> first | trivial | exact False.elim hm

theorem SI.feed {a : Monitor} {input : Input} (h : SI G t a) (hm : Harmless input) : SI G t (Feed a input) := by
  refine ⟨h.holds.feed (fun act => att_of_inv h.minv act) ?_ (fun q _ _ => fresh_of_harmless hm q),
    h.minv.feed_harmless hm⟩
  rintro ⟨now, rfl⟩
  exact False.elim hm

theorem SI.feed_holds {a : Monitor} {input : Input} (h : SI G t a) (hm : Harmless input) :
    Seal G t (Feed a input) :=
  (h.feed hm).holds

/-- The monitor part-way through an edge that began at `a`, before the call is examined: the
frame waiting for its release has keys in `G`, and an active attempt with a recorded wait status
was active with that status and child when the edge began. -/
structure Mid (G : Keys → Prop) (t : Nat) (a b : Monitor) : Prop where
  si : SI G t b
  keyed : Keyed G t b
  wait : ∀ qb, b.active = some t → b.attempts[t]? = some qb → qb.waited.isSome = true →
    a.active = some t ∧ ∃ qa, a.attempts[t]? = some qa ∧ qa.waited.isSome = true ∧ qa.child = qb.child

theorem Mid.congr {a b x : Monitor} (hb : Mid G t a b) (attempts : x.attempts = b.attempts)
    (active : x.active = b.active) (session : x.session = b.session) : Mid G t a x := by
  refine ⟨hb.si.congr attempts active session, ?_, ?_⟩
  · intro keys i r f act p
    rw [active] at act; rw [session] at p
    exact hb.keyed keys i r f act p
  · intro qb act fq
    rw [active] at act; rw [attempts] at fq
    exact hb.wait qb act fq

theorem Mid.accept {a b : Monitor} (hb : Mid G t a b) (bs : ByteArray) : Mid G t a (acceptBytes b bs) := by
  obtain ⟨sess, act, atts⟩ := accept_shape b bs
  refine ⟨⟨hb.si.holds.accept bs, hb.si.minv.acceptBytes bs⟩, ?_, ?_⟩
  · intro keys i r f at_ p
    rw [act] at at_; rw [sess] at p
    exact hb.keyed keys i r f at_ p
  · intro qb at_ fq ws
    rw [act] at at_
    obtain ⟨q, found, same⟩ := atts t qb fq
    obtain ⟨aact, qa, fa, wa, ch⟩ := hb.wait q at_ found (by rw [← same.waited]; exact ws)
    exact ⟨aact, qa, fa, wa, ch.trans same.child.symm⟩

theorem Mid.nsm {a b : Monitor} (hb : Mid G t a b) (raw : ByteArray) : Mid G t a (Feed b (.nsm raw)) := by
  have sess := (feed_eff b (.nsm raw)).1
  refine ⟨hb.si.feed trivial, ?_, ?_⟩
  · intro keys i r f at_ p
    rcases feed_att b (.nsm raw) with ⟨k, ph, _, _⟩ | ⟨act, _⟩
    · rw [sess, ph] at p; cases p
    · rcases act with none | ⟨same, _⟩
      · rw [none] at at_; cases at_
      · rw [same] at at_
        have ap := att_of_inv hb.si.minv at_
        obtain ⟨quietR, _, wt⟩ := advance_att (input := .nsm raw) ap (fun f n c _ i => nomatch i)
        rw [sess, step_eq_advance _ _ quietR] at p
        rcases wt keys i r f p with old | ⟨_, sealed⟩
        · exact hb.keyed keys i r f at_ old
        · simp [sealedBy] at sealed
  · intro qb at_ fq ws
    rcases feed_att b (.nsm raw) with ⟨k, _, act, atts⟩ | ⟨act, atts⟩
    · rw [act] at at_
      have it := Option.some.inj at_
      subst it
      rw [atts] at fq
      simp only [Array.getElem?_push_size, Option.some.injEq] at fq
      subst fq
      simp at ws
    · obtain ⟨q, found, same, _⟩ := atts t qb fq
      rcases act with none | ⟨keep, _⟩
      · rw [none] at at_; cases at_
      · rw [keep] at at_
        obtain ⟨aact, qa, fa, wa, ch⟩ := hb.wait q at_ found (by rw [← same.waited]; exact ws)
        exact ⟨aact, qa, fa, wa, ch.trans same.child.symm⟩

/-- No wait4 on this edge returns the child of attempt `t` once its wait status is recorded. -/
def Once (t : Nat) (a : Monitor) (e : Edge) : Prop :=
  ∀ (q : Attempt) (tid : Tid) (c : Call), a.active = some t → a.attempts[t]? = some q →
    q.waited.isSome = true → q.child = some tid → e.call = some c → c.tid = pid1 → c.nr = 61 →
    c.result = some (Int.ofNat tid.val) → c.args.arg1 = BitVec.ofNat 64 tid.val → c.args.arg3 = 0 → False

open ProvableZdr.Gate.Contracts.Reply (gen_bind_forIn) in
set_option maxHeartbeats 4000000 in
/-- One monitor edge keeps the invariant. -/
theorem Seal.observe {model : Model} {a : Monitor} {e : Edge} (h : Seal G t a) (minv : MInv a)
    (keyed : Keyed G t a) (once : Once t a e) : Seal G t (observe model a e) := by
  have mid0 : Mid G t a a := ⟨⟨h, minv⟩, keyed, fun qb act fb ws => ⟨act, qb, fb, ws, rfl⟩⟩
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine gen_bind_forIn (Q := Mid G t a) _ _ _ _ mid0 ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.congr rfl rfl rfl
      | exact hb.accept _
  · intro b hb
    inv_have_step
    split
    gen_jp_step (Mid G t a)
    · intro r b hb
      refine gen_bind_forIn (Q := Mid G t a) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.nsm raw
      · intro b hb
        repeat' (first
          | gen_jp_step (Mid G t a)
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | exact hb.si.holds
          | exact Seal.congr hb.si.holds rfl rfl rfl
          | exact SI.feed_holds hb.si trivial
          | exact SI.feed_holds (SI.congr hb.si rfl rfl rfl) trivial
          | exact SI.feed_holds (SI.congr (SI.feed (input := .fatal) hb.si trivial) rfl rfl rfl) trivial
          | exact Seal.fileStep hb.si.holds (fun act => att_of_inv hb.si.minv act)
          | (refine Seal.requestStep hb.si.holds hb.si.minv hb.keyed ‹_› ‹_› ?_
             intro it ws tid ch nr hn a1 a3
             subst it
             obtain ⟨aact, qa, fa, wa, same⟩ := hb.wait _ ‹_› ‹_› ws
             exact once qa tid _ aact fa wa (same.trans ch) ‹_› (by simpa using ‹¬(_ != pid1) = true›) nr
               (by rw [← hn]; assumption) a1 a3)
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.congr rfl rfl rfl)
      · exact hJ _ _ hb

end ProvableZdr.Gate.Proof.Sub.SealSite.ReplyFrame
