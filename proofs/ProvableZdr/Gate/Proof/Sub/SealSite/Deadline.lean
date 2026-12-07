import ProvableZdr.Gate.Proof.Sub.SealSite.ActiveAttempt

/-! The deadlines of the active attempt.

From the fork to the reply wake, the deadlines a phase carries are those `requestDeadlines`
computes from the active attempt's start time `q.t` (`DlS`). The start time is set by the clock
call, in the same edge that feeds it to the session; no later edge changes it.

Session level: `step_dlS`. Monitor level: `DlOk` holds on every trace (`monitor_dlOk`), and a valid
monitor waiting to reply has an active attempt whose start time gives the reply deadline
(`waiting_deadline`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (advance_def pause_def emit_def sendFrame_def drain_quiet
  sealBeforeSleep_def noChild_def feed_def modifyAttempt_def requestStep_def fileStep_def
  modifyAttempt_active modifyAttempt_session modifyAttempt_get inv_bind_forIn inv_ite inv_pure inv_have
  inv_have_jp0 inv_have_jp1)

set_option quotPrecheck false
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "SealBeforeSleep" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.sealBeforeSleep
local notation "NoChild" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.noChild
local notation "Pause" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.pause
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- The deadlines of a phase come from the start time `t`. -/
def DlS (t : Option Nat) (s : Session) : Prop :=
  match s.phase with
  | .forking _ _ killAt replyAt | .waitingToKill _ _ killAt replyAt =>
      ∃ t0, t = some t0 ∧ requestDeadlines t0 s.lifetimeMs = some (killAt, replyAt)
  | .collecting _ _ replyAt | .waitingToReply _ _ replyAt _ =>
      ∃ t0 killAt, t = some t0 ∧ requestDeadlines t0 s.lifetimeMs = some (killAt, replyAt)
  | _ => True

section
attribute [local irreducible] requestDeadlines sealRep frameOf

theorem dlS_of_out {t : Option Nat} {s : Session} (o : ¬ AttemptPhase s.phase) : DlS t s := by
  unfold DlS
  split <;> first | trivial | exact (o (by rw [‹s.phase = _›]; trivial)).elim

theorem dlS_of_quiet {t : Option Nat} {s : Session} (q : QuietNext s.phase) : DlS t s :=
  dlS_of_out (quietNext_not_attempt q)

theorem dlS_fresh {t : Option Nat} {s : Session} (fr : Fresh s) : DlS t s := by
  obtain ⟨k, i, h⟩ := fr
  unfold DlS; rw [h]; trivial

theorem dlS_forking {t : Option Nat} {s : Session} {k i ka r t0} (h : s.phase = .forking k i ka r)
    (ht : t = some t0) (hd : requestDeadlines t0 s.lifetimeMs = some (ka, r)) : DlS t s := by
  unfold DlS; rw [h]; exact ⟨t0, ht, hd⟩

theorem dlS_wtk {t : Option Nat} {s : Session} {k i ka r t0} (h : s.phase = .waitingToKill k i ka r)
    (ht : t = some t0) (hd : requestDeadlines t0 s.lifetimeMs = some (ka, r)) : DlS t s := by
  unfold DlS; rw [h]; exact ⟨t0, ht, hd⟩

theorem dlS_collecting {t : Option Nat} {s : Session} {k i r t0 ka} (h : s.phase = .collecting k i r)
    (ht : t = some t0) (hd : requestDeadlines t0 s.lifetimeMs = some (ka, r)) : DlS t s := by
  unfold DlS; rw [h]; exact ⟨t0, ka, ht, hd⟩

theorem dlS_waiting {t : Option Nat} {s : Session} {k i r f t0 ka} (h : s.phase = .waitingToReply k i r f)
    (ht : t = some t0) (hd : requestDeadlines t0 s.lifetimeMs = some (ka, r)) : DlS t s := by
  unfold DlS; rw [h]; exact ⟨t0, ka, ht, hd⟩

theorem dl_of_forking {t : Option Nat} {s : Session} {k i ka r} (h : s.phase = .forking k i ka r)
    (old : DlS t s) : ∃ t0, t = some t0 ∧ requestDeadlines t0 s.lifetimeMs = some (ka, r) := by
  unfold DlS at old; rw [h] at old; exact old

theorem dl_of_wtk {t : Option Nat} {s : Session} {k i ka r} (h : s.phase = .waitingToKill k i ka r)
    (old : DlS t s) : ∃ t0, t = some t0 ∧ requestDeadlines t0 s.lifetimeMs = some (ka, r) := by
  unfold DlS at old; rw [h] at old; exact old

theorem dl_of_collecting {t : Option Nat} {s : Session} {k i r} (h : s.phase = .collecting k i r)
    (old : DlS t s) : ∃ t0 ka, t = some t0 ∧ requestDeadlines t0 s.lifetimeMs = some (ka, r) := by
  unfold DlS at old; rw [h] at old; exact old

theorem dl_of_waiting {t : Option Nat} {s : Session} {k i r f} (h : s.phase = .waitingToReply k i r f)
    (old : DlS t s) : ∃ t0 ka, t = some t0 ∧ requestDeadlines t0 s.lifetimeMs = some (ka, r) := by
  unfold DlS at old; rw [h] at old; exact old

theorem dlS_seal {t : Option Nat} (s : Session) (k i r e o) {t0 ka} (ht : t = some t0)
    (hd : requestDeadlines t0 s.lifetimeMs = some (ka, r)) : DlS t (SealBeforeSleep s k i r e o) := by
  rcases sealBeforeSleep_phase s k i r e o with ⟨g, h⟩ | h
  · refine dlS_waiting (ka := ka) h ht ?_
    rw [sealBeforeSleep_def]; split <;> exact hd
  · exact dlS_of_out (by rw [h]; exact fun x => x)

theorem dlS_noChild {t : Option Nat} (s : Session) (k i r) {t0 ka} (ht : t = some t0)
    (hd : requestDeadlines t0 s.lifetimeMs = some (ka, r)) : DlS t (NoChild s k i r) := by
  rw [noChild_def]; exact dlS_seal _ _ _ _ _ _ ht hd

/-- From an attempt phase, `advance` keeps the deadlines; the start-time inputs carry `t`. -/
theorem advance_dlS {s : Session} {input : Input} {t : Option Nat} (nq : NextQuiet s)
    (att : AttemptPhase s.phase) (old : DlS t s)
    (fit : ∀ t0, (input = .startTime t0 ∨ input = .prepareFailed t0) → t = some t0) :
    DlS t (Advance s input) := by
  rw [advance_def]
  split
  all_goals (try (exfalso; rw [‹s.phase = _›] at att; exact att; done))
  all_goals (try dsimp only)
  all_goals (repeat' split)
  all_goals first
    | exact old
    | exact dlS_of_out (fun x => x)
    | exact dlS_forking rfl (fit _ (.inl rfl)) ‹_›
    | exact dlS_noChild _ _ _ _ (fit _ (.inr rfl)) ‹_›
    | (obtain ⟨t0, ht, hd⟩ := dl_of_forking ‹_› old; exact dlS_noChild _ _ _ _ ht hd)
    | (obtain ⟨t0, ht, hd⟩ := dl_of_forking ‹_› old; exact dlS_wtk rfl ht hd)
    | (obtain ⟨t0, ht, hd⟩ := dl_of_wtk ‹_› old; exact dlS_collecting rfl ht hd)
    | (obtain ⟨t0, ka, ht, hd⟩ := dl_of_collecting ‹_› old; exact dlS_seal _ _ _ _ _ _ ht hd)
    | exact dlS_of_quiet (nq _ _ ‹s.phase = .sending _ _›)
    | exact dlS_of_quiet (t := t) (s := {s with phase := .paused}) trivial

end

theorem step_dlS {s : Session} {input : Input} {t : Option Nat} (nq : NextQuiet s) (old : DlS t s)
    (fit : ∀ t0, (input = .startTime t0 ∨ input = .prepareFailed t0) → t = some t0) :
    DlS t (step s input) := by
  dsimp only [step]
  by_cases att : AttemptPhase s.phase
  · rcases advance_attempt (input := input) nq att with o | ⟨a, _, _⟩
    · rcases drain_out _ _ o with o' | fr
      · exact dlS_of_out o'.1
      · exact dlS_fresh fr
    · rw [drain_quiet _ _ (attempt_not_reading a)]
      exact advance_dlS nq att old fit
  · rcases drain_out _ _ (advance_outside (input := input) ⟨att, nq⟩) with o' | fr
    · exact dlS_of_out o'.1
    · exact dlS_fresh fr

/-! ### The monitor -/

/-- The active attempt's start time gives the phase's deadlines. -/
def DlAct (a : Monitor) : Prop := ∀ j q, a.active = some j → a.attempts[j]? = some q → DlS q.t a.session

structure DlOk (a : Monitor) : Prop where
  act : ActOk a
  dl : a.valid = true → DlAct a

theorem DlOk.congr {a b : Monitor} (h : DlOk a) (act : b.active = a.active) (att : b.attempts = a.attempts)
    (ses : b.session = a.session) (val : b.valid = true → a.valid = true) : DlOk b := by
  refine ⟨h.act.congr act (by rw [att]) ses val, fun v j q e f => ?_⟩
  rw [ses]
  rw [act] at e
  rw [att] at f
  exact h.dl (val v) j q e f

theorem DlOk.modify {a : Monitor} {f : Attempt → Attempt} (h : DlOk a) (ft : ∀ x, (f x).t = x.t) :
    DlOk (ModifyAttempt a f) := by
  refine ⟨h.act.modify, fun v j q e found => ?_⟩
  rw [act_modify_valid] at v
  rw [modifyAttempt_active] at e
  rw [modifyAttempt_session]
  rw [modifyAttempt_get, ite_eq_left e] at found
  obtain ⟨q0, found0, rfl⟩ := Option.map_eq_some_iff.mp found
  rw [ft]
  exact h.dl v j q0 e found0

theorem dlS_fresh_eq {t : Option Nat} {x s : Session} (e : x = s) (fr : Fresh s) : DlS t x := by
  subst e; exact dlS_fresh fr

set_option maxHeartbeats 1000000 in
theorem feed_dlOk {a : Monitor} {input : Input} (h : DlOk a)
    (fit : ∀ t0, (input = .startTime t0 ∨ input = .prepareFailed t0) →
      ∀ j q, a.active = some j → a.attempts[j]? = some q → q.t = some t0) :
    DlOk (Feed a input) := by
  refine ⟨feed_actOk h.act, ?_⟩
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact fun _ _ _ _ _ => dlS_fresh ⟨_, _, ‹_›⟩
    | exact fun _ _ _ _ _ => dlS_fresh_eq (modifyAttempt_session _ _) ⟨_, _, ‹_›⟩
    | exact fun v => Bool.noConfusion v
    | (intro _ j q e; simp only [pure, reduceCtorEq] at e; done)
    | exact fun v j q e f => step_dlS h.act.next (h.dl v j q e f) (fun t0 hin => fit t0 hin j q e f)

/-- The clock call: the start time is set on the active attempt and fed to the session. -/
theorem dl_start {a : Monitor} {k : Keys} {i t : Nat} {F : Attempt → Attempt} {input : Input} (h : DlOk a)
    (hs : a.session.phase = .starting k i) (hF : ∀ x, (F x).t = some t)
    (hin : input = .startTime t ∨ input = .prepareFailed t) : DlOk (Feed (ModifyAttempt a F) input) := by
  have m : DlOk (ModifyAttempt a F) := by
    refine ⟨h.act.modify, fun _ j q _ _ => dlS_fresh ⟨k, i, ?_⟩⟩
    rw [modifyAttempt_session]; exact hs
  refine feed_dlOk m ?_
  intro t0 hin0 j q e found
  rw [modifyAttempt_active] at e
  rw [modifyAttempt_get, ite_eq_left e] at found
  obtain ⟨q0, _, rfl⟩ := Option.map_eq_some_iff.mp found
  rw [hF]
  rcases hin with rfl | rfl <;> rcases hin0 with hin0 | hin0 <;> cases hin0 <;> rfl

theorem DlOk.acceptBytes {a : Monitor} (h : DlOk a) (bs : ByteArray) : DlOk (acceptBytes a bs) := by
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h.congr rfl rfl rfl (fun v => Bool.noConfusion v)
    | exact h.congr rfl rfl rfl (fun v => and_left (and_left v))
    | exact DlOk.modify (h.congr rfl rfl rfl (fun v => and_left (and_left v))) (fun _ => rfl)

syntax "dl_leaf " term : tactic
macro_rules
  | `(tactic| dl_leaf $h) => `(tactic| first
    | exact $h
    | exact ($h).congr rfl rfl rfl id
    | exact ($h).congr rfl rfl rfl (fun v => Bool.noConfusion v)
    | exact ($h).congr rfl rfl rfl and_left
    | exact ($h).congr rfl rfl rfl (fun v => and_left (and_left v))
    | exact DlOk.modify $h (fun _ => rfl)
    | (refine (DlOk.modify $h ?_).congr rfl rfl rfl id; intro _; rfl)
    | exact dl_start $h ‹_› (fun _ => rfl) (.inl rfl)
    | exact dl_start $h ‹_› (fun _ => rfl) (.inr rfl)
    | (refine (feed_dlOk $h ?_).congr rfl rfl rfl (fun v => and_left (and_left v))
       intro t0 hin; rcases hin with hin | hin <;> cases hin)
    | (refine feed_dlOk ?_ ?_
       (dl_leaf $h)
       (intro t0 hin; rcases hin with hin | hin <;> cases hin)))

set_option maxHeartbeats 4000000 in
theorem DlOk.requestStep {a : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int} (h : DlOk a) :
    DlOk (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals dl_leaf h

theorem DlOk.fileStep {a : Monitor} {e : Edge} {c : Call} {n : Int} (h : DlOk a) :
    DlOk (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals dl_leaf h

set_option maxHeartbeats 4000000 in
theorem DlOk.observe {model : Model} {a : Monitor} {e : Edge} (h : DlOk a) : DlOk (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | dl_leaf hb
      | exact hb.acceptBytes _
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact feed_dlOk (input := .nsm raw) hb' (fun t0 hin => by rcases hin with hin | hin <;> cases hin)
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
          | (dl_leaf hb)
          | (apply_assumption; done)
          | fail "LEAF"
    · intro J hJ
      split
      · repeat inv_have_step
        first
          | exact hJ _ _ (hb.congr rfl rfl rfl and_left)
          | exact hJ _ _ (hb.congr rfl rfl rfl (fun v => and_left (and_left v)))
      · exact hJ _ _ hb

theorem dlOk_empty : DlOk ({} : Monitor) :=
  ⟨actOk_empty, fun _ _ _ e => (by cases e)⟩

theorem monitor_dlOk (model : Model) (tr : Trace) : DlOk (monitor model tr) := by
  unfold monitor
  suffices step : ∀ (es : List Edge) (a : Monitor), DlOk a →
      DlOk (es.foldl (fun a e => {(observe model a e) with pos := a.pos + 1}) a) from
    step _ _ dlOk_empty
  intro es
  induction es with
  | nil => intro a h; exact h
  | cons e rest ih => intro a h; exact ih _ ((h.observe (model := model) (e := e)).congr rfl rfl rfl id)

/-- A valid monitor waiting to reply has an active attempt whose start time gives the reply
deadline. -/
theorem waiting_deadline {model : Model} {tr : Trace} (v : (monitor model tr).valid = true) {k i r f}
    (ph : (monitor model tr).session.phase = .waitingToReply k i r f) :
    ∃ j q t killAt, (monitor model tr).active = some j ∧ (monitor model tr).attempts[j]? = some q ∧
      q.t = some t ∧ requestDeadlines t (monitor model tr).session.lifetimeMs = some (killAt, r) := by
  have h := monitor_dlOk model tr
  obtain ⟨j, q, act, found⟩ := waiting_active v ph
  obtain ⟨t, killAt, ht, hd⟩ := dl_of_waiting ph (h.dl v j q act found)
  exact ⟨j, q, t, killAt, act, found, ht, hd⟩

end ProvableZdr.Gate.Proof.Sub.SealSite
