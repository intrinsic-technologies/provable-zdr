import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseResult
import ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor

/-! The session across the release window (piece 4 (c)).

Monitor level, over a stretch of the history that starts with the session waiting to reply:
* a completed PID-1 `clock_nanosleep` with result `-4` keeps the waiting phase
  (`observe_release_retry`);
* an edge without a completed PID-1 call keeps the session, in the waiting phase and in the
  sending phase (`waiting_nsm`, `sending_nsm`, `observe_session_quiet`).

So if the PID-1 completions of the stretch are retries, then one zero-result sleep, and none after
it, the monitor at its end sends the reply frame (`release_window`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (advance_def drain_def feed_def modifyAttempt_def requestStep_def
  fileStep_def reading_def modifyAttempt_active modifyAttempt_session inv_forIn inv_ite inv_pure inv_have
  inv_have_jp0 inv_have_jp1)

set_option quotPrecheck false
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- A valid monitor still waits to reply. -/
structure WaitsIf (k : Keys) (i r : Nat) (f : Frame) (b : Monitor) : Prop where
  intro ::
  out : b.valid = true → b.session.phase = .waitingToReply k i r f

theorem WaitsIf.inval {k i r f} (b : Monitor) : WaitsIf k i r f {b with valid := false} :=
  ⟨fun v => Bool.noConfusion v⟩

theorem WaitsIf.same {S : Session} {b : Monitor} {k i r f} (hb : SesDl S b)
    (ph : S.phase = .waitingToReply k i r f) : WaitsIf k i r f b :=
  ⟨fun _ => by rw [hb.ses]; exact ph⟩

section
attribute [local irreducible] requestDeadlines timespec

set_option maxHeartbeats 4000000 in
/-- The request step of a release sleep interrupted by a signal (`-4`). -/
theorem requestStep_retry {b : Monitor} {S : Session} {q : Attempt} {e : Edge} {c : Call} {k i r f}
    (hb : SesDl S b) (ph : S.phase = .waitingToReply k i r f) (nr : c.nr = 230) :
    WaitsIf k i r f (RequestStep b q e c (-4)) := by
  rw [requestStep_def]
  generalize hrd : requestDeadlines = rd
  rw [nr]
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact WaitsIf.inval _
    | exact absurd ‹(230 : Nat) = _› (by decide)
    | exact (‹(230 : Nat) = 230 → False› rfl).elim
    | exact (‹¬((-4 : Int) == -4) = true› (by decide)).elim
    | exact absurd (release_phase_ne hb ph ‹_›) (fun h => Phase.noConfusion h)
    | exact WaitsIf.same hb ph

end

theorem requestStep_retry' {b : Monitor} {S : Session} {q : Attempt} {e : Edge} {c : Call} {k i r f}
    {n : Int} (hb : SesDl S b) (ph : S.phase = .waitingToReply k i r f) (nr : c.nr = 230)
    (hn : c.result = some n) (res : c.result = some (-4)) :
    WaitsIf k i r f (RequestStep b q e c n) := by
  obtain rfl : n = -4 := Option.some.inj (hn.symm.trans res)
  exact requestStep_retry hb ph nr

theorem retry_fileStep {b : Monitor} {S : Session} {k i r f} {e : Edge} {c : Call} {n : Int}
    (hb : SesDl S b) (ph : S.phase = .waitingToReply k i r f) : WaitsIf k i r f (FileStep b e c n) := by
  have pb : b.session.phase = .waitingToReply k i r f := by rw [hb.ses]; exact ph
  rw [fileStep_waiting pb]
  exact WaitsIf.same hb ph

set_option maxHeartbeats 8000000 in
/-- While the session waits to reply, a completed PID-1 `clock_nanosleep` with result `-4` keeps a
valid monitor waiting. -/
theorem observe_release_retry {model : Model} {a : Monitor} {e : Edge} {c : Call} {k i r f}
    (h : DlOk a) (ph : a.session.phase = .waitingToReply k i r f)
    (hc : e.call = some c) (tid : c.tid = pid1) (nr : c.nr = 230) (res : c.result = some (-4)) :
    WaitsIf k i r f (observe model a e) := by
  suffices key : ∀ S, SesDl S a → S.phase = .waitingToReply k i r f →
      WaitsIf k i r f (observe model a e) from key _ ⟨rfl, h⟩ ph
  intro S h0 phS
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  rw [hc]
  repeat inv_have_step
  refine bind_forIn2 (P := SesDl S) _ _ _ _ h0 ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.inval
      | exact hb.acceptBytes _
  · intro b hb
    inv_have_step
    split
    inv_jp2 (SesDl S)
    · intro r b hb
      refine bind_forIn2 (P := SesDl S) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.nsm phS raw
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
          | exact WaitsIf.inval _
          | (exfalso; apply call_tid_ne tid; assumption)
          | (exfalso; apply call_res_none res; assumption)
          | (exfalso; apply call_res_none' res; assumption)
          | (exfalso; apply call_nr_and nr (show (2 : Nat) ≠ 230 by decide); assumption)
          | (exfalso; apply call_nr_ne nr (show (0 : Nat) ≠ 230 by decide); assumption)
          | (exfalso; apply call_nr_ne nr (show (1 : Nat) ≠ 230 by decide); assumption)
          | (exfalso; apply call_nr_ne nr (show (318 : Nat) ≠ 230 by decide); assumption)
          | (exfalso; apply Phase.noConfusion (release_phase_ne hb phS (p := .retryTruncate) ?_); assumption)
          | (apply requestStep_retry' hb phS nr _ res <;> assumption)
          | exact retry_fileStep hb phS
          | (apply_assumption; done)
    · intro J hJ
      split
      · repeat inv_have_step
        first
          | exact hJ _ _ ⟨hb.ses, hb.ok.congr rfl rfl rfl and_left⟩
          | exact hJ _ _ ⟨hb.ses, hb.ok.congr rfl rfl rfl (fun v => and_left (and_left v))⟩
      · exact hJ _ _ hb

/-- An NSM reply does not move the sending phase. -/
theorem sending_nsm {S : Session} {f nx} (ph : S.phase = .sending f nx) (raw : ByteArray) :
    step S (.nsm raw) = S := by
  obtain ⟨life, p, bytes, acts⟩ := S
  cases ph
  unfold step
  rw [advance_def]
  simp only []
  rw [drain_def]
  simp only [reading_def, Bool.not_false, Bool.true_or, ↓reduceIte, pure, Id.run]

/-! ## The window -/

/-- No PID-1 call of the edge completes. -/
def QuietEdge (y : Edge) : Prop := ∀ c, y.call = some c → c.tid = pid1 → c.result = none

/-- A PID-1 call of the edge completes only as an interrupted `clock_nanosleep`. -/
def RetryEdge (y : Edge) : Prop :=
  ∀ c, y.call = some c → c.tid = pid1 → c.result = none ∨ (c.nr = 230 ∧ c.result = some (-4))

theorem monAt_snoc_session (h : List Edge) (e : Edge) :
    (monAt installed (h ++ [e])).session = (observe installed (monAt installed h) e).session := by
  simp only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem monAt_snoc_valid (h : List Edge) (e : Edge) :
    (monAt installed (h ++ [e])).valid = (observe installed (monAt installed h) e).valid := by
  simp only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem monAt_dlOk (h : List Edge) : DlOk (monAt installed h) := monitor_dlOk installed _

/-- A quiet edge keeps a session that NSM replies do not move. -/
theorem quiet_session {h : List Edge} {y : Edge}
    (nsm : ∀ raw, step (monAt installed h).session (.nsm raw) = (monAt installed h).session)
    (quiet : QuietEdge y) : (monAt installed (h ++ [y])).session = (monAt installed h).session := by
  rw [monAt_snoc_session]
  exact observe_session_quiet nsm quiet

/-- One edge of the retry stretch keeps a valid monitor waiting. -/
theorem retry_step {h : List Edge} {y : Edge} {k i r f}
    (w0 : (monAt installed h).session.phase = .waitingToReply k i r f) (retry : RetryEdge y)
    (valid : (monAt installed (h ++ [y])).valid = true) :
    (monAt installed (h ++ [y])).session.phase = .waitingToReply k i r f := by
  cases hc : y.call with
  | none =>
    rw [quiet_session (waiting_nsm w0) (fun c e _ => by rw [hc] at e; cases e)]
    exact w0
  | some c =>
    by_cases tid : c.tid = pid1
    · rcases retry c hc tid with none_ | ⟨nr, res⟩
      · rw [quiet_session (waiting_nsm w0) (fun c' e _ => by
          rw [hc] at e; cases e; exact none_)]
        exact w0
      · have keep := (observe_release_retry (model := installed) (monAt_dlOk h) w0 hc tid nr res).out
          (by rw [← monAt_snoc_valid]; exact valid)
        rw [monAt_snoc_session]
        exact keep
    · rw [quiet_session (waiting_nsm w0) (fun c' e t => by
        rw [hc] at e; cases e; exact (tid t).elim)]
      exact w0

/-- A stretch of retry edges keeps a valid monitor waiting. -/
theorem retry_stretch {k i r f} : ∀ (A : List Edge) {h : List Edge},
    (monAt installed h).session.phase = .waitingToReply k i r f → (∀ y ∈ A, RetryEdge y) →
    (monAt installed (h ++ A)).valid = true →
    (monAt installed (h ++ A)).session.phase = .waitingToReply k i r f
  | [], h, w0, _, _ => by simpa using w0
  | y :: A, h, w0, retry, valid => by
    have eq : h ++ y :: A = (h ++ [y]) ++ A := by simp
    rw [eq] at valid ⊢
    have v1 := Launch.monAt_valid_prefix installed (h ++ [y]) A valid
    exact retry_stretch A (retry_step w0 (retry y List.mem_cons_self) v1)
      (fun z mem => retry z (List.mem_cons_of_mem _ mem)) valid

/-- A stretch of quiet edges keeps the sending phase. -/
theorem quiet_stretch {f nx} : ∀ (B : List Edge) {h : List Edge},
    (monAt installed h).session.phase = .sending f nx → (∀ y ∈ B, QuietEdge y) →
    (monAt installed (h ++ B)).session.phase = .sending f nx
  | [], h, s0, _ => by simpa using s0
  | y :: B, h, s0, quiet => by
    have eq : h ++ y :: B = (h ++ [y]) ++ B := by simp
    rw [eq]
    apply quiet_stretch B _ (fun z mem => quiet z (List.mem_cons_of_mem _ mem))
    rw [quiet_session (sending_nsm s0) (quiet y List.mem_cons_self)]
    exact s0

end ProvableZdr.Gate.Proof.Sub.SealSite
