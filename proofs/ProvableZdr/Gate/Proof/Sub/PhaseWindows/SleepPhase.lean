import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSiteCore
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSiteAtDefs
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.PrepareWalkCore
import ProvableZdr.Gate.Proof.Sub.SealSite.Deadline
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleasePhase
import ProvableZdr.Gate.Contracts.Reply.MonitorWindow
import ProvableZdr.Gate.Proof.Machine.Cut.IdleCarry

/-! # `SleepPhase`: the monitor half

At PID 1's launch sleep the session waits to kill, with the active attempt's deadlines
(`ExecIsolation.SleepSiteProof.SleepPhase`). The monitor half:

* the last PID-1 `fork` completion `F` of the history returned a positive tid. The monitor is
  valid after `F` (`valid_prefix`), so the session was forking before `F` (any other phase makes
  `requestStep` invalid) and `F` moves it to `waitingToKill` (`fork_waiting`);
* every later edge keeps the session: an edge without a PID-1 call (`monAt_session_peer`), a
  PID-1 `close` with a non-negative result, or a PID-1 `clock_nanosleep` interrupted with `-4`
  (`observe_keep`: `requestStep` changes only the attempt or `valid` on these, and `fileStep`
  does nothing while the session waits to kill);
* a valid monitor waiting to kill has an active attempt whose clock sample gives the phase's
  deadlines (`monitor_dlOk`, `monitor_actOk`).

The code half, that such a window `F … now` exists at the sleep's saved call, is `SleepWindow`,
taken here as a hypothesis (`SleepWindowAt` at states with source facts). It is proved in
`Window.lean` (`sleepWindow_at`, standard axioms, with the main-proof facts as parameters) and plugged in
`WindowWiredSrc.lean` (`sleepPhase_src`) and `WindowWired.lean` (`sleepWindow`, `sleepPhase`). -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch
open Contracts.Attempt (requestStep_def fileStep_def feed_def modifyAttempt_session inv_bind_forIn
  step_eq_advance)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-! ## The window -/

/-- A PID-1 call that keeps a session waiting to kill: a `close` with a non-negative result or a
`clock_nanosleep` interrupted with `-4` (either possibly still pending). -/
def KeepCall (c : Call) : Prop :=
  (c.nr = 3 ∧ ∀ n, c.result = some n → 0 ≤ n) ∨ (c.nr = 230 ∧ ∀ n, c.result = some n → n = -4)

/-- The code half (proved: `sleepWindow_of`, Window.lean). At PID 1's saved launch sleep, the history ends with a
PID-1 `fork` completion with a positive result, followed only by edges whose PID-1 call (if any)
is a kept `close` or an interrupted sleep. The code half of `SleepPhase`: the fork's sign and zero
branches (0x4037ad, 0x4037b3), the three close-sign branches (0x4037e1, 0x403805, 0x403829) and
the EINTR test 0x403852 of the sleep loop. -/
def SleepWindow : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SavedCall h s task entry 230 →
    ∃ pre F post c n, h = pre ++ F :: post ∧ F.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧
      c.result = some n ∧ 0 < n ∧
      ∀ x ∈ post, ∀ c', x.call = some c' → c'.tid = pid1 → KeepCall c'

/-- `SleepWindow` at a state with source facts. -/
def SleepWindowAt : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SourceFacts h s → SavedCall h s task entry 230 →
    ∃ pre F post c n, h = pre ++ F :: post ∧ F.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧
      c.result = some n ∧ 0 < n ∧
      ∀ x ∈ post, ∀ c', x.call = some c' → c'.tid = pid1 → KeepCall c'

/-! ## One edge -/

/-- An NSM reply does not move a session waiting to kill. -/
theorem nsm_wtk {S : Session} {keys j k r} (ph : S.phase = .waitingToKill keys j k r) (raw : ByteArray) :
    step S (.nsm raw) = S := by
  rw [step_eq_advance] <;> rw [Contracts.Attempt.advance_def] <;> simp [ph, Contracts.Attempt.reading_def]

/-- `requestStep` on a kept call changes only the attempt or `valid`. -/
theorem request_keep {b : Monitor} {q : Spec.Gate.Attempt} {e : Edge} {c : Call} {n : Int}
    {keys j k r} (ph : b.session.phase = .waitingToKill keys j k r)
    (kind : (c.nr = 3 ∧ 0 ≤ n) ∨ (c.nr = 230 ∧ n = -4)) :
    (RequestStep b q e c n).session = b.session := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  rcases kind with ⟨nr, pos⟩ | ⟨nr, intr⟩
  · simp only [nr, Id.run, pure]
    repeat' split
    all_goals first
      | rfl
      | exact modifyAttempt_session _ _
      | (exfalso; simp_all; omega)
      | skip
    all_goals fail "leaf"
  · subst intr
    simp only [nr, Id.run, pure]
    repeat' split
    all_goals first
      | rfl
      | exact modifyAttempt_session _ _
      | (exfalso; simp_all)
      | skip
    all_goals fail "leaf"

/-- `fileStep` does nothing while the session waits to kill. -/
theorem file_keep {b : Monitor} {e : Edge} {c : Call} {n : Int} {keys j k r}
    (ph : b.session.phase = .waitingToKill keys j k r) : FileStep b e c n = b := by
  rw [fileStep_def]
  simp only [Id.run, ph]
  rfl

open SealSite (SesIs) in
theorem request_leaf {S : Session} {b : Monitor} {q : Spec.Gate.Attempt} {e : Edge} {c : Call} {n : Int}
    {keys j k r} (phS : S.phase = .waitingToKill keys j k r) (hb : SesIs S b) (kc : KeepCall c)
    (res : c.result = some n) : SesIs S (RequestStep b q e c n) := by
  have hb' : b.session = S := hb
  have ph : b.session.phase = .waitingToKill keys j k r := by rw [hb']; exact phS
  show (RequestStep b q e c n).session = S
  rw [request_keep ph, hb']
  rcases kc with ⟨nr, pos⟩ | ⟨nr, intr⟩
  · exact .inl ⟨nr, pos n res⟩
  · exact .inr ⟨nr, intr n res⟩

open SealSite (SesIs) in
theorem file_leaf {S : Session} {b : Monitor} {e : Edge} {c : Call} {n : Int} {keys j k r}
    (phS : S.phase = .waitingToKill keys j k r) (hb : SesIs S b) : SesIs S (FileStep b e c n) := by
  have hb' : b.session = S := hb
  have ph : b.session.phase = .waitingToKill keys j k r := by rw [hb']; exact phS
  show (FileStep b e c n).session = S
  rw [file_keep ph, hb']

open SealSite (SesIs) in
theorem phase_of_ses {S : Session} {b : Monitor} {keys j k r} (phS : S.phase = .waitingToKill keys j k r)
    (hb : SesIs S b) : b.session.phase = .waitingToKill keys j k r := by
  have hb' : b.session = S := hb
  rw [hb']; exact phS

open SealSite (SesIs) in
set_option maxHeartbeats 4000000 in
/-- One observed edge keeps a session waiting to kill, when its PID-1 call (if any) is kept.
Adapted from Proof/Sub/SealSite/ReleasePhase.lean:44-87 (`observe_session_quiet`). -/
theorem observe_keep {a : Monitor} {e : Edge} {keys j k r}
    (ph : a.session.phase = .waitingToKill keys j k r)
    (kind : ∀ c, e.call = some c → c.tid = pid1 → KeepCall c) :
    (observe installed a e).session = a.session := by
  suffices key : ∀ S, a.session = S → SesIs S (observe installed a e) from key _ rfl
  intro S h
  have phS : S.phase = .waitingToKill keys j k r := h ▸ ph
  have nsmS := nsm_wtk phS
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn (P := SesIs S) _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact (SealSite.acceptBytes_session _ _).trans (show _ = S from hb)
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro rr b hb
      refine inv_bind_forIn (P := SesIs S) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        show (Feed b' (.nsm raw)).session = S
        rw [SealSite.feed_session, show b'.session = S from hb', nsmS]
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | exact hb
          | exact request_leaf phS hb (kind _ ‹_› (by simpa using ‹¬(_ != pid1) = true›)) ‹_›
          | exact file_leaf phS hb
          | (apply_assumption; done)
          | (exfalso
             have phb := phase_of_ses phS hb
             obtain ⟨nr, -⟩ | ⟨nr, -⟩ := kind _ ‹e.call = some _› (by simpa using ‹¬(_ != pid1) = true›) <;>
               clear kind nsmS <;> simp_all)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ hb
      · exact hJ _ _ hb

/-! ## The fork completion -/

/-- A valid PID-1 `fork` completion with a positive result leaves the session waiting to kill:
any phase but `forking` makes `requestStep` invalid, and `forking` steps to `waitingToKill` on
`.forkResult true`. -/
theorem fork_waiting {a : Monitor} {e : Edge} {c : Call} {n : Int} (hc : e.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (res : c.result = some n) (pos : 0 < n)
    (valid : (observe installed a e).valid = true) :
    ∃ keys j k r, (observe installed a e).session.phase = .waitingToKill keys j k r := by
  obtain ⟨b, i, qb, qa, -, -, -, -, -, -, -, -, -, out⟩ := Contracts.Reply.at_call hc who (.inl nr) valid
  rcases out with ⟨hr, -⟩ | ⟨n', hr, eq⟩
  · rw [res] at hr; cases hr
  rw [res] at hr; cases hr
  rw [eq] at valid ⊢
  revert valid
  rw [requestStep_def]
  generalize requestDeadlines = rd
  simp only [nr, Id.run, pure]
  split
  · rename_i keys j k r heq
    split
    · intro v; simp at v
    · intro _
      refine ⟨keys, j, k, r, ?_⟩
      rw [SealSite.feed_session, modifyAttempt_session, show decide (n > 0) = true from decide_eq_true pos]
      rw [step_eq_advance] <;> rw [Contracts.Attempt.advance_def] <;> simp [heq] <;> rfl
  · intro v; simp at v

/-! ## The window -/

theorem monAt_snoc' (g : List Edge) (x : Edge) :
    monAt installed (g ++ [x]) = {observe installed (monAt installed g) x with
      pos := (monAt installed g).pos + 1} := by
  simp only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The session after `pre ++ post` is the one after `pre`, when `pre` ends waiting to kill and
every PID-1 call of `post` is kept. -/
theorem keep_window {keys j k r} : ∀ (post pre : List Edge),
    (monAt installed pre).session.phase = .waitingToKill keys j k r →
    (∀ x ∈ post, ∀ c, x.call = some c → c.tid = pid1 → KeepCall c) →
    (monAt installed (pre ++ post)).session = (monAt installed pre).session
  | [], pre, _, _ => by rw [List.append_nil]
  | x :: rest, pre, ph, keep => by
    have one : (monAt installed (pre ++ [x])).session = (monAt installed pre).session := by
      rw [monAt_snoc']
      exact observe_keep ph (keep x (List.mem_cons_self ..))
    have ph' : (monAt installed (pre ++ [x])).session.phase = .waitingToKill keys j k r := by
      rw [one]; exact ph
    have rest' := keep_window rest (pre ++ [x]) ph' (fun y hy => keep y (List.mem_cons_of_mem _ hy))
    rw [show pre ++ x :: rest = (pre ++ [x]) ++ rest by simp, rest', one]

/-- A valid monitor waiting to kill has an active attempt whose clock sample gives the phase's
deadlines. -/
theorem wtk_deadlines {h : List Edge} {keys j k r} (valid : (monAt installed h).valid = true)
    (ph : (monAt installed h).session.phase = .waitingToKill keys j k r) :
    ∃ i q t, Active h i q ∧ q.t = some t ∧
      requestDeadlines t (monAt installed h).session.lifetimeMs = some (k, r) := by
  have act := SealSite.monitor_actOk installed (history h)
  have some := act.active valid (by
    change SealSite.AttemptPhase (monAt installed h).session.phase
    rw [ph]; trivial)
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp some
  have found := Array.getElem?_eq_getElem (act.bound i hi)
  obtain ⟨t, ht, hd⟩ := SealSite.dl_of_wtk ph
    ((SealSite.monitor_dlOk installed (history h)).dl valid i _ hi found)
  exact ⟨i, _, t, ⟨hi, found⟩, ht, hd⟩

/-! ## `SleepPhase` -/

/-- `SleepPhase` from the code half `SleepWindow` (standard axioms). -/
theorem sleepPhase_of (window : SleepWindow) : ExecIsolation.SleepSiteProof.SleepPhase := by
  intro h s w task entry inv saved
  obtain ⟨pre, F, post, c, n, rfl, hc, who, nr, res, pos, keep⟩ := window inv saved
  have valid : (monAt installed (pre ++ F :: post)).valid = true := inv.endpoint.monitor
  have split : pre ++ F :: post = (pre ++ [F]) ++ post := by simp
  have validF : (monAt installed (pre ++ [F])).valid = true :=
    Contracts.Reply.valid_prefix (m := installed) (suffix := post) (by rw [← split]; exact valid)
  rw [monAt_snoc'] at validF
  obtain ⟨keys, j, k, r, ph⟩ := fork_waiting hc who nr res pos validF
  have phF : (monAt installed (pre ++ [F])).session.phase = .waitingToKill keys j k r := by
    rw [monAt_snoc']; exact ph
  have same := keep_window post (pre ++ [F]) phF keep
  have phH : (monAt installed (pre ++ F :: post)).session.phase = .waitingToKill keys j k r := by
    rw [split, same]; exact phF
  obtain ⟨i, q, t, active, ht, hd⟩ := wtk_deadlines valid phH
  exact ⟨keys, j, k, r, i, q, t, active, phH, ht, hd⟩

/-- `SleepPhase` at a state with source facts, from `SleepWindowAt`. -/
theorem sleepPhase_at (window : SleepWindowAt) : ExecIsolation.SleepSiteProof.SleepPhaseAt := by
  intro h s w task entry inv src saved
  obtain ⟨pre, F, post, c, n, rfl, hc, who, nr, res, pos, keep⟩ := window inv src saved
  have valid : (monAt installed (pre ++ F :: post)).valid = true := inv.endpoint.monitor
  have split : pre ++ F :: post = (pre ++ [F]) ++ post := by simp
  have validF : (monAt installed (pre ++ [F])).valid = true :=
    Contracts.Reply.valid_prefix (m := installed) (suffix := post) (by rw [← split]; exact valid)
  rw [monAt_snoc'] at validF
  obtain ⟨keys, j, k, r, ph⟩ := fork_waiting hc who nr res pos validF
  have phF : (monAt installed (pre ++ [F])).session.phase = .waitingToKill keys j k r := by
    rw [monAt_snoc']; exact ph
  have same := keep_window post (pre ++ [F]) phF keep
  have phH : (monAt installed (pre ++ F :: post)).session.phase = .waitingToKill keys j k r := by
    rw [split, same]; exact phF
  obtain ⟨i, q, t, active, ht, hd⟩ := wtk_deadlines valid phH
  exact ⟨keys, j, k, r, i, q, t, active, phH, ht, hd⟩

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
