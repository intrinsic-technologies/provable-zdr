import ProvableZdr.Gate.Contracts.Attempt.Observe

/-! An active attempt for every phase of a request.

From the dispatch of a request (`.starting`) to the completion of its reply frame
(`.sending f _` with `f.kind = 0x82`), a valid monitor has an active attempt. The release wake at
`.waitingToReply` therefore takes `requestStep`, whose guards (validity) fix its arguments.

Session level: an attempt phase after `step` was one before, or is a fresh `.starting` from a
dispatched request (`step_attempt`). The completion of a reply frame leaves the attempt phases
(`step_sent`): every frame is sent with a non-attempt phase to follow (`NextQuiet`).
Monitor level: `ActOk` holds across `feed` and `observe`, and on every trace (`monitor_actOk`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (advance_def pause_def emit_def sendFrame_def reading_def drain_def
  sealBeforeSleep_def noChild_def drain_quiet feed_def modifyAttempt_def requestStep_def fileStep_def
  modifyAttempt_active modifyAttempt_session inv_bind_forIn inv_ite inv_pure inv_have inv_have_jp0 inv_have_jp1)

expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch as act_dispatch_def
expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.rejectLoad as act_rejectLoad_def

set_option quotPrecheck false
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Drain" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.drain
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading
local notation "SealBeforeSleep" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.sealBeforeSleep
local notation "NoChild" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.noChild
local notation "Pause" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.pause
local notation "SendFrame" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.sendFrame
local notation "RejectLoad" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.rejectLoad
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- The phases of a request attempt, from its dispatch to the end of its reply frame. -/
def AttemptPhase : Phase → Prop
  | .starting .. | .forking .. | .waitingToKill .. | .collecting .. | .waitingToReply .. => True
  | .sending f _ => f.kind = 0x82
  | _ => False

/-- The phases a frame is sent with, to follow it. -/
def QuietNext : Phase → Prop
  | .attest | .load .. | .weights .. | .ready .. | .paused => True
  | _ => False

/-- Every frame in flight is followed by a quiet phase. -/
def NextQuiet (s : Session) : Prop := ∀ f nx, s.phase = .sending f nx → QuietNext nx

theorem quietNext_not_attempt {p : Phase} (q : QuietNext p) : ¬ AttemptPhase p := by
  cases p <;> simp_all [QuietNext, AttemptPhase]

theorem quietNext_not_sending {p : Phase} (q : QuietNext p) : ∀ f nx, p ≠ .sending f nx := by
  intro f nx eq; subst eq; exact q

theorem sealReady_kind {keys : Keys} {f : Frame} (h : sealReady keys = some f) : f.kind = 0x85 := by
  unfold sealReady at h
  cases g : Hpke.gcmSeal keys.rep readyNonce readyAAD "READY".toUTF8 <;> simp_all [Option.bind_eq_some_iff]
  obtain ⟨_, rfl⟩ := h
  rfl

theorem sealBeforeSleep_phase (s : Session) (k i r e o) :
    (∃ f, (SealBeforeSleep s k i r e o).phase = .waitingToReply k i r f) ∨
      (SealBeforeSleep s k i r e o).phase = .truncating := by
  rw [sealBeforeSleep_def]
  cases sealRep k i (frameOf e o) with
  | none => right; simp [pause_def]
  | some f => left; exact ⟨f, by simp [emit_def]⟩

/-! ### `advance` -/

/-- Outside an attempt, with quiet frames. -/
def Out (s : Session) : Prop := ¬ AttemptPhase s.phase ∧ NextQuiet s

theorem out_of {t : Session} (a : ¬ AttemptPhase t.phase) (ns : ∀ f nx, t.phase ≠ .sending f nx) : Out t :=
  ⟨a, fun f nx h => (ns f nx h).elim⟩

theorem out_quiet {t : Session} (q : QuietNext t.phase) : Out t :=
  out_of (quietNext_not_attempt q) (quietNext_not_sending q)

theorem out_pause (s : Session) : Out (Pause s) := by
  rw [pause_def]; exact out_of (fun h => h) (fun _ _ h => Phase.noConfusion h)

theorem out_sendFrame (s : Session) (f : Frame) (nx : Phase) (k : f.kind ≠ 0x82) (q : QuietNext nx) :
    Out (SendFrame s f nx) := by
  rw [sendFrame_def, emit_def]
  refine ⟨k, fun g n h => ?_⟩
  cases h
  exact q

theorem out_rejectLoad (s : Session) : Out (RejectLoad s) := by
  rw [act_rejectLoad_def]; exact out_sendFrame _ _ _ (by decide) trivial

/-- From a phase outside an attempt, `advance` stays outside, and keeps the frames quiet. -/
theorem advance_outside {s : Session} {input : Input} (o : Out s) : Out (Advance s input) := by
  obtain ⟨out, nq⟩ := o
  rw [advance_def]
  split
  all_goals (try (exfalso; apply out; rw [‹s.phase = _›]; exact trivial; done))
  all_goals (try (exact ⟨out, nq⟩; done))
  all_goals (repeat' split)
  all_goals first
    | exact ⟨out, nq⟩
    | exact out_pause _
    | exact out_rejectLoad _
    | exact out_of (fun h => h) (fun _ _ h => Phase.noConfusion h)
    | exact out_quiet (nq _ _ ‹s.phase = _›)
    | (refine out_sendFrame _ _ _ ?_ trivial
       first | (show (0x81 : UInt8) ≠ 0x82; decide) | (rw [sealReady_kind ‹_›]; decide))


/-! ### `dispatch` and `drain` -/

/-- A freshly dispatched request. -/
def Fresh (s : Session) : Prop := ∃ k i, s.phase = .starting k i

theorem fresh_next {t : Session} (fr : Fresh t) : NextQuiet t := by
  obtain ⟨k, i, h⟩ := fr; intro f nx e; rw [h] at e; cases e

theorem reading_quiet {p : Phase} (rd : Reading p = true) : QuietNext p := by
  cases p <;> simp_all [reading_def, QuietNext]

theorem attempt_not_reading {p : Phase} (att : AttemptPhase p) : Reading p = false := by
  cases p <;> simp_all [AttemptPhase, reading_def]

theorem fresh_not_reading {t : Session} (fr : Fresh t) : Reading t.phase = false := by
  obtain ⟨k, i, h⟩ := fr; rw [h]; simp [reading_def]

/-- A frame dispatched in a reading phase leaves the session outside an attempt, or starts one. -/
theorem dispatch_cases {t : Session} (rd : Reading t.phase = true) (f : Frame) :
    Out (Dispatch t f) ∨ Fresh (Dispatch t f) := by
  have q := reading_quiet rd
  rw [act_dispatch_def]
  split
  all_goals (try dsimp only)
  all_goals (repeat' split)
  all_goals first
    | exact .inl (out_pause _)
    | exact .inl (out_rejectLoad _)
    | exact .inr ⟨_, _, rfl⟩
    | exact .inl (out_of (fun h => h) (fun _ _ h => Phase.noConfusion h))
    | (refine .inl (out_sendFrame _ _ _ ?_ q); show (0x84 : UInt8) ≠ 0x82; decide)

theorem drain_dispatch {fuel : Nat} (ih : ∀ t, Out t → Out (Drain fuel t) ∨ Fresh (Drain fuel t))
    {u : Session} (rd : Reading u.phase = true) (f : Frame) :
    Out (Drain fuel (Dispatch u f)) ∨ Fresh (Drain fuel (Dispatch u f)) := by
  rcases dispatch_cases rd f with d | d
  · exact ih _ d
  · right; rw [drain_quiet _ _ (fresh_not_reading d)]; exact d

/-- From outside an attempt, draining leaves the session outside, or in a fresh `.starting`. -/
theorem drain_out : ∀ (fuel : Nat) (t : Session), Out t → Out (Drain fuel t) ∨ Fresh (Drain fuel t) := by
  intro fuel
  induction fuel with
  | zero => intro t h; rw [drain_def]; exact .inl h
  | succ fuel ih =>
    intro t h
    rw [drain_def]
    dsimp only [Id.run, pure, bind]
    by_cases cond : (!Reading t.phase || decide (t.pending.size < 8)) = true
    · rw [ite_eq_left cond]; exact .inl h
    · rw [ite_eq_right cond]
      have rd : Reading t.phase = true := by
        cases r : Reading t.phase
        · simp [r] at cond
        · rfl
      split
      · exact .inl (out_pause _)
      · split
        · exact .inl h
        · refine drain_dispatch ih ?_ _
          exact rd

/-! ### `advance` inside an attempt -/

/-- The result of `advance` from an attempt phase: outside, or still in the attempt (and then the
input did not complete a frame). -/
def AttStep (s : Session) (input : Input) (t : Session) : Prop :=
  Out t ∨ (AttemptPhase t.phase ∧ NextQuiet t ∧ ∀ f n c, s.phase = .sending f n → input ≠ .sent c)

theorem attStep_keep {s t : Session} {input : Input} (a : AttemptPhase t.phase)
    (ns : ∀ f nx, t.phase ≠ .sending f nx) (hs : ∀ f nx, s.phase ≠ .sending f nx) : AttStep s input t :=
  .inr ⟨a, fun f nx h => (ns f nx h).elim, fun f n _ h => (hs f n h).elim⟩

theorem attStep_sendFrame (s' : Session) (f : Frame) (nx : Phase) {s : Session} {input : Input}
    (q : QuietNext nx) (hs : ∀ g n, s.phase ≠ .sending g n) : AttStep s input (SendFrame s' f nx) := by
  by_cases k : f.kind = 0x82
  · right
    rw [sendFrame_def, emit_def]
    exact ⟨k, fun g n h => by cases h; exact q, fun g n _ h => (hs g n h).elim⟩
  · exact .inl (out_sendFrame _ _ _ k q)

theorem attStep_seal (s' : Session) (k i r e o) {s : Session} {input : Input}
    (hs : ∀ g n, s.phase ≠ .sending g n) : AttStep s input (SealBeforeSleep s' k i r e o) := by
  rcases sealBeforeSleep_phase s' k i r e o with ⟨g, h⟩ | h
  · exact attStep_keep (by rw [h]; trivial) (fun _ _ e => by rw [h] at e; cases e) hs
  · exact .inl (out_of (by rw [h]; exact fun x => x) (fun _ _ e => by rw [h] at e; cases e))

theorem attStep_noChild (s' : Session) (k i r) {s : Session} {input : Input}
    (hs : ∀ g n, s.phase ≠ .sending g n) : AttStep s input (NoChild s' k i r) := by
  rw [noChild_def]; exact attStep_seal _ _ _ _ _ _ hs

section
-- `split` leaves `requestDeadlines t _ = some _` among the hypotheses; `assumption` must not unfold it.
attribute [local irreducible] requestDeadlines sealRep frameOf

theorem advance_attempt {s : Session} {input : Input} (nq : NextQuiet s) (att : AttemptPhase s.phase) :
    AttStep s input (Advance s input) := by
  rw [advance_def]
  split
  all_goals (try (exfalso; rw [‹s.phase = _›] at att; exact att; done))
  all_goals (try dsimp only)
  all_goals (repeat' split)
  all_goals first
    | exact .inl (out_pause _)
    | (have q := nq _ _ ‹s.phase = .sending _ _›; exact .inl (out_quiet q))
    | (have hp := ‹s.phase = _›; refine attStep_noChild _ _ _ _ ?_
       intro _ _ h; rw [hp] at h; exact Phase.noConfusion h)
    | (have hp := ‹s.phase = _›; refine attStep_seal _ _ _ _ _ _ ?_
       intro _ _ h; rw [hp] at h; exact Phase.noConfusion h)
    | (have hp := ‹s.phase = _›; refine attStep_sendFrame _ _ _ trivial ?_
       intro _ _ h; rw [hp] at h; exact Phase.noConfusion h)
    | (have hp := ‹s.phase = _›; refine attStep_keep trivial (fun _ _ h => Phase.noConfusion h) ?_
       intro _ _ h; rw [hp] at h; exact Phase.noConfusion h)
    | (refine .inr ⟨att, nq, ?_⟩
       intro f n c hp hi
       first | exact Input.noConfusion hi | (subst hi; cases c <;> simp_all))

end

/-! ### `step` -/

theorem out_or_fresh {t : Session} {X : Prop} (h : Out t ∨ Fresh t) :
    NextQuiet t ∧ (AttemptPhase t.phase → Fresh t ∨ X) := by
  rcases h with o | fr
  · exact ⟨o.2, fun a => (o.1 a).elim⟩
  · exact ⟨fresh_next fr, fun _ => .inl fr⟩

/-- Across `step`, frames stay quiet; an attempt phase after it is a fresh `.starting`, or continues
an attempt phase whose input did not complete a frame. -/
theorem step_cases {s : Session} {input : Input} (nq : NextQuiet s) :
    NextQuiet (step s input) ∧ (AttemptPhase (step s input).phase → Fresh (step s input) ∨
      (AttemptPhase s.phase ∧ ∀ f n c, s.phase = .sending f n → input ≠ .sent c)) := by
  dsimp only [step]
  by_cases att : AttemptPhase s.phase
  · rcases advance_attempt (input := input) nq att with o | ⟨a, q, ns⟩
    · exact out_or_fresh (drain_out _ _ o)
    · rw [drain_quiet _ _ (attempt_not_reading a)]; exact ⟨q, fun _ => .inr ⟨att, ns⟩⟩
  · exact out_or_fresh (drain_out _ _ (advance_outside ⟨att, nq⟩))

/-! ### The monitor -/

/-- A valid monitor in an attempt phase has an active attempt; frames are quiet. -/
structure ActOk (a : Monitor) : Prop where
  next : NextQuiet a.session
  active : a.valid = true → AttemptPhase a.session.phase → a.active.isSome = true
  bound : ∀ j, a.active = some j → j < a.attempts.size

theorem act_modify_valid (a : Monitor) (f : Attempt → Attempt) : (ModifyAttempt a f).valid = a.valid := by
  rw [modifyAttempt_def]; split <;> rfl

theorem act_modify_size (a : Monitor) (f : Attempt → Attempt) :
    (ModifyAttempt a f).attempts.size = a.attempts.size := by
  rw [modifyAttempt_def]; split <;> simp

theorem and_left {x y : Bool} (h : (x && y) = true) : x = true := by
  cases x <;> simp_all

theorem isSome_of_not_isNone {x : Option Nat} (h : ¬ x.isNone = true) : x.isSome = true := by
  cases x <;> simp_all

theorem push_bound {i n : Nat} (ne : ¬(i != n) = true) : ∀ j, some i = some j → j < n + 1 := by
  intro j e; cases e; simp at ne; omega

theorem ActOk.congr {a b : Monitor} (h : ActOk a) (act : b.active = a.active)
    (size : b.attempts.size = a.attempts.size) (ses : b.session = a.session)
    (val : b.valid = true → a.valid = true) : ActOk b := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ses]; exact h.next
  · intro v att; rw [ses] at att; rw [act]; exact h.active (val v) att
  · intro j e; rw [act] at e; rw [size]; exact h.bound j e

theorem ActOk.modify {a : Monitor} {f : Attempt → Attempt} (h : ActOk a) : ActOk (ModifyAttempt a f) :=
  h.congr (modifyAttempt_active a f) (act_modify_size a f) (modifyAttempt_session a f)
    (fun v => by rw [act_modify_valid] at v; exact v)

theorem clear_not_attempt {s s' : Session} {c : Bool} {f : Frame} {n : Phase}
    (sc : AttemptPhase s'.phase → Fresh s' ∨
      (AttemptPhase s.phase ∧ ∀ f n c', s.phase = .sending f n → Input.sent c ≠ .sent c'))
    (hp : s.phase = .sending f n) (nf : ∀ k i, s'.phase = .starting k i → False) : ¬ AttemptPhase s'.phase := by
  intro att
  rcases sc att with ⟨k, i, e⟩ | ⟨_, ns⟩
  · exact nf k i e
  · exact ns f n c hp rfl

theorem keep_active {a : Monitor} {s' : Session} {X : Prop} (h : ActOk a)
    (sc : AttemptPhase s'.phase → Fresh s' ∨ (AttemptPhase a.session.phase ∧ X))
    (nf : ∀ k i, s'.phase = .starting k i → False) (v : a.valid = true) (att : AttemptPhase s'.phase) :
    a.active.isSome = true := by
  rcases sc att with ⟨k, i, e⟩ | ⟨old, _⟩
  · exact (nf k i e).elim
  · exact h.active v old

set_option maxHeartbeats 1000000 in
theorem feed_actOk {a : Monitor} {input : Input} (h : ActOk a) : ActOk (Feed a input) := by
  have sc := step_cases (input := input) h.next
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals (try simp only [modifyAttempt_session, act_modify_valid, act_modify_size, Array.size_push, pure])
  all_goals first
    | exact sc.1
    | exact fun _ _ => rfl
    | exact fun v => Bool.noConfusion v
    | exact h.bound
    | (intro j e; cases e; done)
    | exact push_bound ‹_›
    | exact fun _ _ => isSome_of_not_isNone ‹_›
    | exact fun _ att => (clear_not_attempt sc.2 ‹_› ‹_› att).elim
    | exact keep_active h sc.2 ‹_›

theorem ActOk.acceptBytes {a : Monitor} (h : ActOk a) (bs : ByteArray) : ActOk (acceptBytes a bs) := by
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h.congr rfl rfl rfl (fun v => Bool.noConfusion v)
    | exact h.congr rfl rfl rfl (fun v => and_left (and_left v))
    | exact ActOk.modify (h.congr rfl rfl rfl (fun v => and_left (and_left v)))

/-- Leaves of the observed edge: compositions of record updates, `ModifyAttempt` and `Feed`. -/
syntax "act_leaf " term : tactic
macro_rules
  | `(tactic| act_leaf $h) => `(tactic| first
    | exact $h
    | exact ($h).congr rfl rfl rfl id
    | exact ($h).congr rfl rfl rfl (fun v => Bool.noConfusion v)
    | exact ($h).congr rfl rfl rfl and_left
    | exact ($h).congr rfl rfl rfl (fun v => and_left (and_left v))
    | exact ActOk.modify $h
    | exact (ActOk.modify $h).congr rfl rfl rfl id
    | (apply feed_actOk; act_leaf $h))

set_option maxHeartbeats 2000000 in
theorem ActOk.requestStep {a : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int} (h : ActOk a) :
    ActOk (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals act_leaf h

theorem ActOk.fileStep {a : Monitor} {e : Edge} {c : Call} {n : Int} (h : ActOk a) :
    ActOk (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals act_leaf h

set_option maxHeartbeats 4000000 in
theorem ActOk.observe {model : Model} {a : Monitor} {e : Edge} (h : ActOk a) : ActOk (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | act_leaf hb
      | exact hb.acceptBytes _
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact feed_actOk (input := .nsm raw) hb'
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | (exact hb.fileStep)
          | (exact hb.requestStep)
          | (act_leaf hb)
          | (exact feed_actOk ((feed_actOk hb).congr rfl rfl rfl and_left))
          | (exact feed_actOk ((feed_actOk hb).congr rfl rfl rfl (fun v => and_left (and_left v))))
          | (apply_assumption)
    · intro J hJ
      split
      · repeat inv_have_step
        first
          | exact hJ _ _ (hb.congr rfl rfl rfl and_left)
          | exact hJ _ _ (hb.congr rfl rfl rfl (fun v => and_left (and_left v)))
      · exact hJ _ _ hb

theorem actOk_empty : ActOk ({} : Monitor) :=
  ⟨fun _ _ h => (by cases h), fun _ att => att.elim, fun _ e => (by cases e)⟩

theorem monitor_actOk (model : Model) (tr : Trace) : ActOk (monitor model tr) := by
  unfold monitor
  suffices step : ∀ (es : List Edge) (a : Monitor), ActOk a →
      ActOk (es.foldl (fun a e => {(observe model a e) with pos := a.pos + 1}) a) from
    step _ _ actOk_empty
  intro es
  induction es with
  | nil => intro a h; exact h
  | cons e rest ih => intro a h; exact ih _ ((h.observe (model := model) (e := e)).congr rfl rfl rfl id)

/-- A valid monitor waiting to reply has an active attempt. -/
theorem waiting_active {model : Model} {tr : Trace} (v : (monitor model tr).valid = true) {k i r f}
    (ph : (monitor model tr).session.phase = .waitingToReply k i r f) :
    ∃ j q, (monitor model tr).active = some j ∧ (monitor model tr).attempts[j]? = some q := by
  have h := monitor_actOk model tr
  have s := h.active v (by rw [ph]; trivial)
  obtain ⟨j, e⟩ := Option.isSome_iff_exists.mp s
  exact ⟨j, _, e, Array.getElem?_eq_getElem (h.bound j e)⟩

end ProvableZdr.Gate.Proof.Sub.SealSite
