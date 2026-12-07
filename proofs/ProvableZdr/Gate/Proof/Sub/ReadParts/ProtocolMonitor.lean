import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolIndex

/-!
# The monitor's ready index across the fold

`IndexOk` (`ProtocolIndex.lean`) holds of the monitor's active index, attempt
count and session phase after every edge: `step_mid` lifts `advance_ok` and
`drain_mid` through a session step, `feed_ok` adds the attempt push,
`MonOk.observe` covers one observed edge, and `monitor_ok` the whole fold.
`monitorReadyIndex` reads off its `index` field at a `.ready` phase.
-/

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (feed_def modifyAttempt_def requestStep_def fileStep_def
  modifyAttempt_active modifyAttempt_session inv_bind_forIn inv_ite inv_pure inv_have
  inv_have_jp0 inv_have_jp1)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance

theorem step_mid {act n} {s : Session} {input : Input} (old : IndexOk act n s.phase) :
    IndexMid (activeAfter s.phase input act) n (step s input).phase := by
  unfold step
  exact drain_mid _ _ (advance_ok old).mid

theorem modifyAttempt_size (a : Monitor) (f : Attempt → Attempt) :
    (ModifyAttempt a f).attempts.size = a.attempts.size := by
  rw [modifyAttempt_def]; split <;> simp

/-! ### `feed` -/

theorem activeAfter_sent_reply {p f nx c act} (hp : p = Phase.sending f nx) (k : (f.kind == 130) = true) :
    activeAfter p (.sent c) act = none := by
  subst hp; simp only [activeAfter]; simp_all

theorem activeAfter_sent_other {p f nx c act} (hp : p = Phase.sending f nx) (k : ¬(f.kind == 130) = true) :
    activeAfter p (.sent c) act = act := by
  subst hp; simp only [activeAfter]; simp_all

theorem activeAfter_not_sent {p input act} (h : ∀ c, input = Input.sent c → False) :
    activeAfter p input act = act := by
  unfold activeAfter; split
  · exact (h _ rfl).elim
  · rfl

theorem activeAfter_not_sending {p input act} (h : ∀ f nx, p = Phase.sending f nx → False) :
    activeAfter p input act = act := by
  unfold activeAfter; split
  · exact (h _ _ rfl).elim
  · rfl

theorem IndexMid.ok_of_not_starting {act n p} (mid : IndexMid act n p)
    (h : ∀ k i, p = Phase.starting k i → False) : IndexOk act n p :=
  ⟨mid.allows, fun m e => (mid.index m e).resolve_right fun ⟨_, k, hp⟩ => h k n hp⟩

theorem IndexMid.ok_of_active {act n p} (mid : IndexMid act n p) (h : ¬act.isNone = true) : IndexOk act n p :=
  ⟨mid.allows, fun m e => (mid.index m e).resolve_right fun ⟨hn, _⟩ => h (by rw [hn]; rfl)⟩

theorem IndexMid.invalid {act n p k i} (mid : IndexMid act n p) (hp : p = Phase.starting k i)
    (ne : (i != n) = true) : IndexOk act n p := by
  refine ⟨mid.allows, fun m e => (mid.index m e).resolve_right ?_⟩
  rintro ⟨_, k', hp'⟩
  rw [hp] at hp'
  cases hp'
  simp at ne

theorem IndexOk.push {n p k i} (hp : p = Phase.starting k i) (eq : ¬(i != n) = true) :
    IndexOk (some i) (n + 1) p := by
  have eq : i = n := by simpa using eq
  subst hp eq
  exact ⟨fun _ => trivial, fun m e => by simp only [phaseIndex, Option.some.injEq] at e; exact e.symm⟩

/-- `P a`: the index invariant of a monitor. -/
abbrev MonOk (a : Monitor) : Prop := IndexOk a.active a.attempts.size a.session.phase

set_option maxHeartbeats 1000000 in
theorem feed_ok {a : Monitor} {input : Input} (old : MonOk a) : MonOk (Feed a input) := by
  have mid := step_mid (input := input) old
  unfold MonOk
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals (try simp only [modifyAttempt_session, modifyAttempt_size, Array.size_push, pure] at *)
  all_goals (first
    | (rw [activeAfter_sent_reply (by assumption) (by assumption)] at mid)
    | (rw [activeAfter_sent_other (by assumption) (by assumption)] at mid)
    | (rw [activeAfter_not_sent (by assumption)] at mid)
    | (rw [activeAfter_not_sending (by assumption)] at mid))
  all_goals first
    | exact IndexOk.push (by assumption) (by assumption)
    | exact mid.invalid (by assumption) (by assumption)
    | exact mid.ok_of_active (by assumption)
    | exact mid.ok_of_not_starting (by assumption)

/-! ### `observe` and the fold -/

theorem MonOk.congr {a b : Monitor} (h : MonOk a) (act : b.active = a.active)
    (size : b.attempts.size = a.attempts.size) (ses : b.session = a.session) : MonOk b := by
  unfold MonOk; rw [act, size, ses]; exact h

theorem MonOk.modify {a : Monitor} {f : Attempt → Attempt} (h : MonOk a) : MonOk (ModifyAttempt a f) :=
  h.congr (modifyAttempt_active a f) (modifyAttempt_size a f) (modifyAttempt_session a f)

theorem MonOk.acceptBytes {a : Monitor} (h : MonOk a) (bs : ByteArray) : MonOk (acceptBytes a bs) := by
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h
    | exact MonOk.modify (a := {a with valid := _, sentBytes := _}) h

/-- Leaves of the request and file steps: compositions of record updates, `ModifyAttempt` and `Feed`. -/
macro "mon_leaf " h:ident : tactic => `(tactic| first
  | exact $h
  | exact MonOk.modify $h
  | exact feed_ok $h
  | exact feed_ok (MonOk.modify $h)
  | exact feed_ok (feed_ok $h)
  | exact feed_ok (MonOk.congr (MonOk.modify $h) rfl rfl rfl)
  | exact MonOk.congr (feed_ok $h) rfl rfl rfl
  | exact feed_ok (MonOk.congr $h rfl rfl rfl)
  | exact feed_ok (MonOk.congr (feed_ok $h) rfl rfl rfl))

set_option maxHeartbeats 2000000 in
theorem MonOk.requestStep {a : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int} (h : MonOk a) :
    MonOk (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals mon_leaf h

theorem MonOk.fileStep {a : Monitor} {e : Edge} {c : Call} {n : Int} (h : MonOk a) : MonOk (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals mon_leaf h

set_option maxHeartbeats 4000000 in
theorem MonOk.observe {model : Model} {a : Monitor} {e : Edge} (h : MonOk a) : MonOk (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact MonOk.congr hb rfl rfl rfl
      | exact hb.acceptBytes _
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact feed_ok (input := .nsm raw) hb'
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
          | (mon_leaf hb)
          | (exact feed_ok (MonOk.congr (feed_ok hb) rfl rfl rfl))
          | (apply_assumption)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (MonOk.congr hb rfl rfl rfl)
      · exact hJ _ _ hb

theorem monOk_empty : MonOk ({} : Monitor) := by
  refine ⟨fun h => (by simp at h), fun m e => ?_⟩
  simp only [phaseIndex, Option.some.injEq] at e
  exact e.symm

theorem monitor_ok (model : Model) (tr : Trace) : MonOk (monitor model tr) := by
  unfold monitor
  suffices step : ∀ (es : List Edge) (a : Monitor), MonOk a →
      MonOk (es.foldl (fun a e => {(observe model a e) with pos := a.pos + 1}) a) from
    step _ _ monOk_empty
  intro es
  induction es with
  | nil => intro a h; exact h
  | cons e rest ih => intro a h; exact ih _ (MonOk.congr (h.observe (model := model) (e := e)) rfl rfl rfl)

/-- With no attempt active, the ready counter equals the number of attempts started. -/
theorem monitorReadyIndex : MonitorReadyIndex := by
  intro h s w _ k i ph _
  have ok := monitor_ok installed (history h)
  exact ok.index i (by rw [show (monitor installed (history h)).session.phase = .ready k i from ph]; rfl)

end ProvableZdr.Gate.Proof.ReadParts
