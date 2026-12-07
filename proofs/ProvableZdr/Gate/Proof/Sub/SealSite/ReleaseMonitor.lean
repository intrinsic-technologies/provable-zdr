import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold

/-! The session across the release window, with any sleep results (piece 4 (d)).

Monitor level. `release_window` needs every PID-1 completion before the last sleep to be a retry
(`-4`). Here the earlier completions are only known to be `clock_nanosleep`s (`SleepEdge`), with
any result. The window phases are the reply wait, the fatal pause (`.truncating`) and the reply
frame in flight (`WinPhase`); the active attempt stays the same throughout:
* an edge with no completed PID-1 call keeps the session and the attempt (`observe_frame_quiet`);
* a completed PID-1 `clock_nanosleep` keeps a valid monitor in the window phases, and the sleep
  came while waiting (`observe_window_call`): outside the wait, the request step of an active
  attempt rejects it.

So the last sleep, with result zero, came while waiting, and moved the session to the reply frame
(`release_window_sleep`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (advance_def drain_def feed_def modifyAttempt_def requestStep_def
  fileStep_def reading_def pause_def modifyAttempt_active modifyAttempt_session inv_bind_forIn inv_forIn
  inv_ite inv_pure inv_have inv_have_jp0 inv_have_jp1)
open ProvableZdr.Gate.Contracts.Reply (wake_phase)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-! ## Session and `feed` -/

/-- The phases of the release window. -/
def WinPhase (k : Keys) (i r : Nat) (f : Frame) (p : Phase) : Prop :=
  p = .waitingToReply k i r f ∨ p = .truncating ∨ ∃ nx, p = .sending f nx

theorem truncating_nsm {S : Session} (ph : S.phase = .truncating) (raw : ByteArray) :
    step S (.nsm raw) = S := by
  obtain ⟨life, p, bytes, acts⟩ := S
  cases ph
  unfold step
  rw [advance_def]
  simp only []
  rw [drain_def]
  simp only [reading_def, Bool.not_false, Bool.true_or, ↓reduceIte, pure, Id.run]

theorem win_nsm {k i r f} {S : Session} (ph : WinPhase k i r f S.phase) (raw : ByteArray) :
    step S (.nsm raw) = S := by
  rcases ph with ph | ph | ⟨nx, ph⟩
  · exact waiting_nsm ph raw
  · exact truncating_nsm ph raw
  · exact sending_nsm ph raw

theorem win_not_starting {k i r f} {p : Phase} (ph : WinPhase k i r f p) (k' : Keys) (i' : Nat) :
    p ≠ .starting k' i' := by
  rcases ph with rfl | rfl | ⟨nx, rfl⟩ <;> exact fun h => Phase.noConfusion h

/-- A fatal input pauses the reply wait. -/
theorem fatal_waiting {S : Session} {k i r f} (ph : S.phase = .waitingToReply k i r f) :
    (step S .fatal).phase = .truncating := by
  obtain ⟨life, p, bytes, acts⟩ := S
  cases ph
  unfold step
  rw [advance_def]
  simp only [pause_def]
  rw [drain_def]
  simp only [reading_def, Bool.not_false, Bool.true_or, ↓reduceIte, pure, Id.run]

/-- `feed` keeps the attempts when the input is no send completion and starts no attempt. -/
theorem feed_frame {a : Monitor} {input : Input} (hs : ∀ x, input ≠ .sent x)
    (hst : ∀ k i, (step a.session input).phase ≠ .starting k i) :
    (Feed a input).active = a.active ∧ (Feed a input).attempts = a.attempts := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact (hst _ _ ‹_›).elim
    | exact (hs _ ‹_›).elim
    | exact ⟨rfl, rfl⟩

theorem acceptBytes_frame (a : Monitor) (bs : ByteArray) :
    (acceptBytes a bs).active = a.active ∧ (acceptBytes a bs).attempts.size = a.attempts.size := by
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨modifyAttempt_active _ _, act_modify_size _ _⟩

/-! ## The frame: session `S`, attempt `j` of `m` active -/

/-- The session is `S`, and attempt `j` of `m` is active. -/
def Fr (S : Session) (j m : Nat) (b : Monitor) : Prop :=
  b.session = S ∧ b.active = some j ∧ b.attempts.size = m

theorem Fr.acceptBytes {S j m} {b : Monitor} (h : Fr S j m b) (bs : ByteArray) :
    Fr S j m (acceptBytes b bs) := by
  obtain ⟨act, size⟩ := acceptBytes_frame b bs
  exact ⟨(acceptBytes_session _ _).trans h.1, act.trans h.2.1, size.trans h.2.2⟩

theorem Fr.nsm {S j m} {b : Monitor} {k i r f} (h : Fr S j m b) (ph : WinPhase k i r f S.phase)
    (raw : ByteArray) : Fr S j m (Feed b (.nsm raw)) := by
  have st : step b.session (.nsm raw) = b.session := by rw [h.1]; exact win_nsm ph raw
  obtain ⟨act, att⟩ := feed_frame (a := b) (input := .nsm raw) (by intro x e; cases e)
    (fun k' i' e => win_not_starting ph k' i' (by rw [st, h.1] at e; exact e))
  exact ⟨by rw [feed_session, st, h.1], act.trans h.2.1, by rw [att]; exact h.2.2⟩

set_option maxHeartbeats 4000000 in
/-- An edge with no completed PID-1 call keeps the session and the active attempt, in the window
phases. -/
theorem observe_frame_quiet {model : Model} {a : Monitor} {e : Edge} {S : Session} {j m : Nat} {k i r f}
    (h0 : Fr S j m a) (ph : WinPhase k i r f S.phase) (quiet : QuietEdge e) :
    Fr S j m (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn (P := Fr S j m) _ _ _ _ h0 ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.acceptBytes _
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn (P := Fr S j m) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.nsm ph raw
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | exact hb
          | exact (no_result quiet ‹_› ‹_› ‹_›).elim
          | (apply_assumption)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ hb
      · exact hJ _ _ hb

/-! ## A completed sleep -/

/-- After a completed PID-1 sleep: if valid, the sleep came while waiting, the phase is a window
phase, and attempt `j` of `m` is still active. -/
structure WinAfter (S : Session) (k : Keys) (i r : Nat) (f : Frame) (j m : Nat) (b : Monitor) : Prop where
  intro ::
  out : b.valid = true → S.phase = .waitingToReply k i r f ∧ WinPhase k i r f b.session.phase ∧
    b.active = some j ∧ b.attempts.size = m

theorem WinAfter.inval {S k i r f j m} (b : Monitor) : WinAfter S k i r f j m {b with valid := false} :=
  ⟨fun v => Bool.noConfusion v⟩

theorem win_keep {S : Session} {b : Monitor} {k i r f j m} (hb : Fr S j m b)
    (ph : S.phase = .waitingToReply k i r f) : WinAfter S k i r f j m b :=
  ⟨fun _ => ⟨ph, .inl (hb.1 ▸ ph), hb.2.1, hb.2.2⟩⟩

theorem win_fatal {S : Session} {b : Monitor} {k i r f j m} (hb : Fr S j m b)
    (ph : S.phase = .waitingToReply k i r f) : WinAfter S k i r f j m (Feed b .fatal) := by
  refine ⟨fun _ => ?_⟩
  have st : (step b.session .fatal).phase = .truncating := fatal_waiting (hb.1 ▸ ph)
  obtain ⟨act, att⟩ := feed_frame (a := b) (input := .fatal) (by intro x e; cases e)
    (by intro k' i' e; rw [st] at e; cases e)
  refine ⟨ph, .inr (.inl ?_), act.trans hb.2.1, by rw [att]; exact hb.2.2⟩
  rw [feed_session]; exact st

theorem win_wake {S : Session} {b : Monitor} {k i r f j m} {G : Attempt → Attempt} (hb : Fr S j m b)
    (ph : S.phase = .waitingToReply k i r f) (w : Nat) :
    WinAfter S k i r f j m (Feed (ModifyAttempt b G) (.wake w)) := by
  refine ⟨fun _ => ?_⟩
  have pb : (ModifyAttempt b G).session.phase = .waitingToReply k i r f := by
    rw [modifyAttempt_session, hb.1]; exact ph
  have win : WinPhase k i r f (step (ModifyAttempt b G).session (.wake w)).phase := by
    rw [wake_phase pb w]
    split
    · exact .inl rfl
    · exact .inr (.inr ⟨_, rfl⟩)
  obtain ⟨act, att⟩ := feed_frame (a := ModifyAttempt b G) (input := .wake w) (by intro x e; cases e)
    (win_not_starting win)
  refine ⟨ph, ?_, ?_, ?_⟩
  · rw [feed_session]; exact win
  · rw [act, modifyAttempt_active]; exact hb.2.1
  · rw [att, act_modify_size]; exact hb.2.2

theorem win_ne {S : Session} {b : Monitor} {j m} {p q : Phase} (hb : Fr S j m b) (ph : S.phase = p)
    (h : b.session.phase = q) : q = p := by
  rw [← h, hb.1, ph]

section
attribute [local irreducible] requestDeadlines timespec

set_option maxHeartbeats 4000000 in
/-- The request step of a completed sleep, in the window phases. -/
theorem requestStep_window {b : Monitor} {S : Session} {q : Attempt} {e : Edge} {c : Call} {n : Int}
    {k i r f j m} (hb : Fr S j m b) (ph : WinPhase k i r f S.phase) (nr : c.nr = 230) :
    WinAfter S k i r f j m (RequestStep b q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  rw [nr]
  dsimp only [Id.run]
  rcases ph with ph | ph | ⟨nx, ph⟩
  · repeat' split
    all_goals first
      | exact WinAfter.inval _
      | exact absurd ‹(230 : Nat) = _› (by decide)
      | exact (‹(230 : Nat) = 230 → False› rfl).elim
      | exact absurd (win_ne hb ph ‹_›) (fun h => Phase.noConfusion h)
      | exact win_keep hb ph
      | exact win_fatal hb ph
      | exact win_wake hb ph _
  all_goals
    repeat' split
    all_goals first
      | exact WinAfter.inval _
      | exact absurd ‹(230 : Nat) = _› (by decide)
      | exact (‹(230 : Nat) = 230 → False› rfl).elim
      | exact absurd (win_ne hb ph ‹_›) (fun h => Phase.noConfusion h)

end

theorem win_retry {S : Session} {b : Monitor} {j m} {k i r f} (hb : Fr S j m b)
    (ph : WinPhase k i r f S.phase) (h : b.session.phase = .retryTruncate) : False := by
  rw [hb.1] at h
  rcases ph with ph | ph | ⟨nx, ph⟩ <;> rw [ph] at h <;> cases h

theorem win_noActive {S : Session} {b : Monitor} {j m} (hb : Fr S j m b)
    (hn : ∀ j', b.active = some j' → False) : False :=
  hn j hb.2.1

theorem win_noAttempt {S : Session} {b : Monitor} {j m j'} (hb : Fr S j m b) (lt : j < m)
    (hj : b.active = some j') (hq : ∀ q, b.attempts[j']? = some q → False) : False := by
  have e : j' = j := Option.some.inj (hj.symm.trans hb.2.1)
  subst e
  exact hq _ (Array.getElem?_eq_getElem (by rw [hb.2.2]; exact lt))

set_option maxHeartbeats 8000000 in
/-- A completed PID-1 `clock_nanosleep`, from a window phase with an active attempt: if the monitor
stays valid, the sleep came while waiting, and the phase and the attempt stay in the window. -/
theorem observe_window_call {model : Model} {a : Monitor} {e : Edge} {c : Call} {n : Int}
    {S : Session} {j m : Nat} {k i r f}
    (h0 : Fr S j m a) (ph : WinPhase k i r f S.phase) (lt : j < m)
    (hc : e.call = some c) (tid : c.tid = pid1) (nr : c.nr = 230) (res : c.result = some n) :
    WinAfter S k i r f j m (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  rw [hc]
  repeat inv_have_step
  refine bind_forIn2 (P := Fr S j m) _ _ _ _ h0 ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.acceptBytes _
  · intro b hb
    inv_have_step
    split
    inv_jp2 (Fr S j m)
    · intro r b hb
      refine bind_forIn2 (P := Fr S j m) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.nsm ph raw
      · intro b hb
        repeat' (first
          | inv_have_small
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals (try simp only [Option.some.injEq] at *)
        all_goals (try subst_vars)
        all_goals first
          | exact WinAfter.inval _
          | (exfalso; apply call_tid_ne tid; assumption)
          | (exfalso; apply call_res_none res; assumption)
          | (exfalso; apply call_res_none' res; assumption)
          | (exfalso; apply call_nr_and nr (show (2 : Nat) ≠ 230 by decide); assumption)
          | (exfalso; apply call_nr_ne nr (show (0 : Nat) ≠ 230 by decide); assumption)
          | (exfalso; apply call_nr_ne nr (show (1 : Nat) ≠ 230 by decide); assumption)
          | (exfalso; apply call_nr_ne nr (show (318 : Nat) ≠ 230 by decide); assumption)
          | (exfalso; apply win_retry hb ph; assumption)
          | exact requestStep_window hb ph nr
          | (exfalso; apply win_noActive hb; assumption)
          | (exfalso; apply win_noAttempt hb lt <;> assumption)
          | (apply_assumption; done)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ hb
      · exact hJ _ _ hb

/-! ## The window -/

/-- A PID-1 call of the edge completes only as a `clock_nanosleep`. -/
def SleepEdge (y : Edge) : Prop := ∀ c, y.call = some c → c.tid = pid1 → c.result = none ∨ c.nr = 230

theorem monAt_snoc_active (h : List Edge) (e : Edge) :
    (monAt installed (h ++ [e])).active = (observe installed (monAt installed h) e).active := by
  simp only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem monAt_snoc_attempts (h : List Edge) (e : Edge) :
    (monAt installed (h ++ [e])).attempts = (observe installed (monAt installed h) e).attempts := by
  simp only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- One edge of the window. -/
theorem window_step {h : List Edge} {y : Edge} {k i r f} {j m : Nat}
    (w0 : WinPhase k i r f (monAt installed h).session.phase)
    (a0 : (monAt installed h).active = some j) (s0 : (monAt installed h).attempts.size = m) (lt : j < m)
    (sleep : SleepEdge y) (valid : (monAt installed (h ++ [y])).valid = true) :
    WinPhase k i r f (monAt installed (h ++ [y])).session.phase ∧
      (monAt installed (h ++ [y])).active = some j ∧ (monAt installed (h ++ [y])).attempts.size = m := by
  have fr : Fr (monAt installed h).session j m (monAt installed h) := ⟨rfl, a0, s0⟩
  rw [monAt_snoc_session, monAt_snoc_active, monAt_snoc_attempts]
  rw [monAt_snoc_valid] at valid
  by_cases done : ∃ c n, y.call = some c ∧ c.tid = pid1 ∧ c.result = some n
  · obtain ⟨c, n, hc, tid, res⟩ := done
    have nr : c.nr = 230 := by
      rcases sleep c hc tid with none_ | nr
      · rw [res] at none_; cases none_
      · exact nr
    obtain ⟨_, win, act, size⟩ := (observe_window_call (model := installed) fr w0 lt hc tid nr res).out valid
    exact ⟨win, act, size⟩
  · have quiet : QuietEdge y := fun c hc tid => by
      cases hr : c.result with
      | none => rfl
      | some n => exact (done ⟨c, n, hc, tid, hr⟩).elim
    obtain ⟨ses, act, size⟩ := observe_frame_quiet (model := installed) fr w0 quiet
    exact ⟨by rw [ses]; exact w0, act, size⟩

/-- A stretch of sleep edges keeps a valid monitor in the window, with the same active attempt. -/
theorem window_stretch {k i r f} {j m : Nat} (lt : j < m) : ∀ (A : List Edge) {h : List Edge},
    WinPhase k i r f (monAt installed h).session.phase → (monAt installed h).active = some j →
    (monAt installed h).attempts.size = m → (∀ y ∈ A, SleepEdge y) →
    (monAt installed (h ++ A)).valid = true →
    WinPhase k i r f (monAt installed (h ++ A)).session.phase ∧
      (monAt installed (h ++ A)).active = some j ∧ (monAt installed (h ++ A)).attempts.size = m
  | [], h, w0, a0, s0, _, _ => by simp only [List.append_nil]; exact ⟨w0, a0, s0⟩
  | y :: A, h, w0, a0, s0, sleep, valid => by
    have eq : h ++ y :: A = (h ++ [y]) ++ A := by simp
    rw [eq] at valid ⊢
    have v1 := Launch.monAt_valid_prefix installed (h ++ [y]) A valid
    obtain ⟨w1, a1, s1⟩ := window_step w0 a0 s0 lt (sleep y List.mem_cons_self) v1
    exact window_stretch lt A w1 a1 s1 (fun z mem => sleep z (List.mem_cons_of_mem _ mem)) valid

/-- The release window with any sleep results: from the waiting phase, sleep edges, one zero-result
sleep, then quiet edges leave a valid monitor sending the reply frame. -/
theorem release_window_sleep {pre A B : List Edge} {x : Edge} {c : Call} {k i r f}
    (w0 : (monAt installed pre).session.phase = .waitingToReply k i r f)
    (sleep : ∀ y ∈ A, SleepEdge y) (hc : x.call = some c) (tid : c.tid = pid1) (nr : c.nr = 230)
    (res : c.result = some 0) (quiet : ∀ y ∈ B, QuietEdge y)
    (valid : (monAt installed (pre ++ A ++ x :: B)).valid = true) :
    (monAt installed (pre ++ A ++ x :: B)).session.phase = .sending f (wakeNext k i) := by
  have eq : pre ++ A ++ x :: B = (pre ++ A ++ [x]) ++ B := by simp
  rw [eq] at valid ⊢
  have vx := Launch.monAt_valid_prefix installed (pre ++ A ++ [x]) B valid
  have vA := Launch.monAt_valid_prefix installed (pre ++ A) [x] vx
  have v0 := Launch.monAt_valid_prefix installed pre A vA
  have act := monitor_actOk installed (history pre)
  have isSome := act.active v0 (by
    change AttemptPhase (monAt installed pre).session.phase
    rw [w0]; trivial)
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp isSome
  have lt := act.bound j hj
  obtain ⟨wA, aA, sA⟩ := window_stretch lt A (.inl w0) hj rfl sleep vA
  have fr : Fr (monAt installed (pre ++ A)).session j _ (monAt installed (pre ++ A)) := ⟨rfl, aA, sA⟩
  rw [monAt_snoc_valid] at vx
  obtain ⟨waiting, _⟩ := (observe_window_call (model := installed) fr wA lt hc tid nr res).out vx
  apply quiet_stretch B _ quiet
  have sends := (observe_release_zero (model := installed) (monAt_dlOk (pre ++ A)) waiting hc tid nr res).out vx
  rw [monAt_snoc_session]
  exact sends

end ProvableZdr.Gate.Proof.Sub.SealSite
