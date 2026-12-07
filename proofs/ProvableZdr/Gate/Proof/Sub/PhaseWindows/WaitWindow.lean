import ProvableZdr.Gate.Contracts.Reply.MonitorFinish
import ProvableZdr.Gate.Contracts.Reply.ObserveShape
import ProvableZdr.Gate.Contracts.Attempt.Premises
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory

/-!
# Terminal waits in an emitting attempt's window

From a terminal session phase (`truncating`, `retryTruncate`, `paused`) the monitor stays terminal
and records no new reply byte (`observe_erel`): `acceptBytes` needs a `sending` phase. A completed
PID-1 wait4 that fails, or that returns the active attempt's child without passing it exactly
(`arg1 = tid`, `arg3 = 0`), leaves the session terminal (`wait_terminal`).

So in an emitting attempt whose child `tid` was forked at `F`, a terminal session at `K + 1` with
`F ≤ K` comes after the exact reap that recorded `waited` (`reap_before_terminal`), and:

* `no_failed_wait`: no PID-1 wait4 fails before the fork (`win_fork` needs a live session at `F`)
  or after it ahead of the first reap of `tid`;
* `first_reap_exact`: the first reap of `tid` after the fork passes `tid` exactly.
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser
open Contracts.Attempt (requestStep_def fileStep_def feed_def modifyAttempt_get modifyAttempt_session
  inv_bind_forIn step_fatal_phase recAt_monitor monitor_inv Reaps)
open Contracts.Reply
open Launch (isTerminalPhase isTerminalPhase_step isTerminalPhase_step_waitError)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-! ## From a terminal phase, no new reply -/

/-- From a terminal phase at `a`, `x` is terminal and each reply recorded in `x` was recorded in
`a`. (A disjunction, not an implication, so that the observer walk's `intro` leaves it alone.) -/
def ERel (a x : Monitor) : Prop :=
  isTerminalPhase a.session.phase = false ∨ (isTerminalPhase x.session.phase = true ∧
    ∀ (j : Nat) (q' : Attempt), x.attempts[j]? = some q' → q'.emittedReply.isSome = true →
      ∃ q : Attempt, a.attempts[j]? = some q ∧ q.emittedReply.isSome = true)

theorem ERel.intro {a x : Monitor}
    (f : isTerminalPhase a.session.phase = true → isTerminalPhase x.session.phase = true ∧
      ∀ (j : Nat) (q' : Attempt), x.attempts[j]? = some q' → q'.emittedReply.isSome = true →
        ∃ q : Attempt, a.attempts[j]? = some q ∧ q.emittedReply.isSome = true) : ERel a x := by
  cases t : isTerminalPhase a.session.phase
  · exact .inl t
  · exact .inr (f t)

theorem ERel.holds {a x : Monitor} (r : ERel a x) (t : isTerminalPhase a.session.phase = true) :
    isTerminalPhase x.session.phase = true ∧
      ∀ (j : Nat) (q' : Attempt), x.attempts[j]? = some q' → q'.emittedReply.isSome = true →
        ∃ q : Attempt, a.attempts[j]? = some q ∧ q.emittedReply.isSome = true := by
  rcases r with f | g
  · rw [t] at f; cases f
  · exact g

theorem ERel.refl (a : Monitor) : ERel a a := ERel.intro fun t => ⟨t, fun _ q' h e => ⟨q', h, e⟩⟩

theorem ERel.trans {a b x : Monitor} (r : ERel a b) (s : ERel b x) : ERel a x := by
  refine ERel.intro fun t => ?_
  obtain ⟨tb, back1⟩ := r.holds t
  obtain ⟨tx, back2⟩ := s.holds tb
  refine ⟨tx, fun j q' h e => ?_⟩
  obtain ⟨qb, hb, eb⟩ := back2 j q' h e
  exact back1 j qb hb eb

theorem e_fields {a x : Monitor} (att : x.attempts = a.attempts) (ses : x.session = a.session) :
    ERel a x :=
  ERel.intro fun t => ⟨by rw [ses]; exact t, fun _ q' h e => ⟨q', by rw [← att]; exact h, e⟩⟩

theorem e_modify {a : Monitor} {f : Attempt → Attempt} (keep : ∀ q, (f q).emittedReply = q.emittedReply) :
    ERel a (ModifyAttempt a f) := by
  refine ERel.intro fun t => ⟨by rw [modifyAttempt_session]; exact t, fun j q' h e => ?_⟩
  rw [modifyAttempt_get] at h
  split at h
  · cases hq : a.attempts[j]? with
    | none => rw [hq] at h; cases h
    | some q => rw [hq] at h; cases h; exact ⟨q, rfl, by rw [← keep q]; exact e⟩
  · exact ⟨q', h, e⟩

theorem e_feed (a : Monitor) (input : Input) : ERel a (Feed a input) := by
  refine ERel.intro fun t => ?_
  have st := isTerminalPhase_step input t
  rw [feed_def]
  dsimp only [Id.run]
  generalize step a.session input = s at st ⊢
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact ⟨st, fun _ q' h e => ⟨q', h, e⟩⟩
    | (exfalso; simp_all [isTerminalPhase]; done)
    | skip
  all_goals fail "leaf"

theorem acceptBytes_e (a : Monitor) (bs : ByteArray) : ERel a (acceptBytes a bs) := by
  refine ERel.intro fun t => ?_
  unfold acceptBytes
  dsimp only [Id.run]
  split
  all_goals first
    | exact ⟨t, fun _ q' h e => ⟨q', h, e⟩⟩
    | (exfalso; rename_i heq; rw [heq] at t; simp [isTerminalPhase] at t)

set_option maxHeartbeats 1000000 in
theorem requestStep_e (a : Monitor) (q : Attempt) (e : Edge) (c : Call) (n : Int) :
    ERel a (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact e_feed _ _
    | exact e_modify (by intro _; rfl)
    | (refine ERel.trans ?_ (e_feed _ _); first
        | exact e_modify (by intro _; rfl)
        | exact ERel.refl _)
    | exact ERel.refl _
    | skip
  all_goals fail "leaf"

set_option maxHeartbeats 1000000 in
theorem fileStep_e (a : Monitor) (e : Edge) (c : Call) (n : Int) : ERel a (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact e_feed _ _
    | (refine ERel.trans ?_ (e_feed _ _); exact ERel.refl _)
    | exact ERel.refl _
    | skip
  all_goals fail "leaf"

/-- A leaf of the observer walk, from the relation `hb : ERel a b` to the current monitor.
Field-only updates of `b` close by unfolding `ERel` (it reads only the session and attempts). -/
local macro "e_leaf" : tactic => `(tactic| first
  | assumption
  | (refine ERel.trans ?_ (e_feed _ _); assumption)
  | (refine ERel.trans ?_ (acceptBytes_e _ _); assumption)
  | (refine ERel.trans ?_ (fileStep_e _ _ _ _); assumption)
  | (refine ERel.trans ?_ (requestStep_e _ _ _ _ _); assumption)
  | (refine ERel.trans ?_ (e_feed _ _); have := ‹ERel _ _›.trans (e_feed _ Input.fatal); assumption))

set_option maxHeartbeats 1000000 in
/-- One observed edge from a terminal phase: still terminal, no new reply. (The walk is the one
of `observe_c`.) -/
theorem observe_erel (m : Model) (a : Monitor) (e : Edge) : ERel a (observe m a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ (ERel.refl a) ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals e_leaf
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.trans (e_feed b' (.nsm raw))
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | e_leaf
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ hb
      · exact hJ _ _ hb

theorem erel_edge {h : List Edge} {k : Nat} {e : Edge} (he : h[k]? = some e) :
    ERel (monK h k) (monK h (k + 1)) := by
  obtain ⟨att, -, ses, -⟩ := monK_snoc he
  exact (observe_erel installed (monK h k) e).trans (e_fields att ses)

theorem erel_mono (h : List Edge) {k k' : Nat} (le : k ≤ k') : ERel (monK h k) (monK h k') := by
  induction k' with
  | zero => obtain rfl : k = 0 := by omega
            exact ERel.refl _
  | succ n ih =>
    by_cases hk : k = n + 1
    · subst hk; exact ERel.refl _
    · rcases Nat.lt_or_ge n h.length with lt | ge
      · exact (ih (by omega)).trans (erel_edge (List.getElem?_eq_getElem lt))
      · have same : h.take (n + 1) = h.take n := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        show ERel _ (cutMon (h.take (n + 1)))
        rw [same]; exact ih (by omega)

theorem cls_done_of_terminal {p : Phase} (t : isTerminalPhase p = true) : cls p = .done := by
  cases p <;> first | rfl | (simp [isTerminalPhase] at t)

/-! ## Waits that end the session -/

theorem fatal_terminal (s : Session) : isTerminalPhase (step s .fatal).phase = true := by
  rcases step_fatal_phase s with h | h | h <;> rw [h] <;> rfl

/-- A completed PID-1 wait4 that failed, or that returned without passing the attempt's child
exactly, leaves the session terminal. -/
theorem wait_req_term {b : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int} (h61 : c.nr = 61)
    (cond : n < 0 ∨ ∃ t : Tid, q.child = some t ∧
      ¬(n = Int.ofNat t.val ∧ c.args.arg1 = BitVec.ofNat 64 t.val ∧ c.args.arg3 = 0)) :
    (RequestStep b q e c n).valid = true → isTerminalPhase (RequestStep b q e c n).session.phase = true := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  split
  all_goals (try (exfalso; omega))
  all_goals (try (exfalso; exact ‹c.nr = 61 → False› h61))
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | (intro v; simp at v; done)
    | (intro _; rw [(feed_eff _ _).1, modifyAttempt_session]; exact isTerminalPhase_step_waitError _)
    | (intro _; rw [(feed_eff _ _).1]; exact fatal_terminal _)
    | (exfalso; simp_all; done)
    | (intro _; exfalso; simp_all; done)
    | skip
  all_goals fail "leaf"

/-- A completed PID-1 wait4 that failed, or that returned without passing the active attempt's
child exactly, leaves the session terminal. -/
theorem wait_terminal {a : Monitor} {e : Edge} {c : Call} {n : Int} (hc : e.call = some c)
    (who : c.tid = pid1) (h61 : c.nr = 61) (hn : c.result = some n)
    (valid : (observe installed a e).valid = true)
    (cond : n < 0 ∨ ∀ i qa, a.active = some i → a.attempts[i]? = some qa → ∃ t : Tid,
      qa.child = some t ∧ ¬(n = Int.ofNat t.val ∧ c.args.arg1 = BitVec.ofNat 64 t.val ∧ c.args.arg3 = 0)) :
    isTerminalPhase (observe installed a e).session.phase = true := by
  obtain ⟨b, i, qb, qa, _, _, _, aact, hqa, ch, _, _, _, res⟩ := at_call hc who (.inr (.inl h61)) valid
  rcases res with ⟨hr, _⟩ | ⟨n', hr, eq⟩
  · rw [hn] at hr; cases hr
  rw [hn] at hr; cases hr
  rw [eq] at valid ⊢
  refine wait_req_term h61 ?_ valid
  rcases cond with neg | inexact
  · exact .inl neg
  · obtain ⟨t, ct, bad⟩ := inexact i qa aact hqa
    exact .inr ⟨t, by rw [ch]; exact ct, bad⟩

/-! ## The window of an emitting attempt -/

/-- In an emitting attempt whose child `tid` was forked at attempt index `t`, a terminal session
at `K + 1`, with `K` at or after the fork, comes after the reap that recorded `waited`: an exact
PID-1 reap of `tid` after the fork and no later than `K`. -/
theorem reap_before_terminal {h : List Edge} {idx : Nat} {q : Attempt} {tid : Tid} {t : Nat}
    {fork : Edge} {c : Call} (valid : (cutMon h).valid = true)
    (recd : (cutMon h).attempts[idx]? = some q) (later : NoEarlierNext h idx q)
    (emits : q.emittedReply.isSome = true) (forkAt : (attemptEdges ⟨h, none⟩ q)[t]? = some fork)
    (call : fork.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) (big : 0 < tid.val)
    {K : Nat} (inside : K < h.length) (after : q.beginAt + 1 + t ≤ K)
    (term : isTerminalPhase (monK h (K + 1)).session.phase = true) :
    ∃ (W : Nat) (x : Edge) (d : Call), q.beginAt + 1 + t < W ∧ W ≤ K ∧ h[W]? = some x ∧
      x.call = some d ∧ d.tid = pid1 ∧ d.nr = 61 ∧ d.result = some (Int.ofNat tid.val) ∧
      d.args.arg1 = BitVec.ofNat 64 tid.val ∧ d.args.arg3 = 0 := by
  obtain ⟨_, eF⟩ := pos_of forkAt
  have wF := win_of_edge recd later forkAt
  obtain ⟨⟨qa, hqa, noChild⟩, _, _, born⟩ := win_fork wF valid eF call who nr result
  -- the record at `K + 1` already emitted
  obtain ⟨_, back⟩ := (erel_mono h (show K + 1 ≤ h.length by omega)).holds term
  obtain ⟨q1, h1, em1⟩ := back idx q (by rw [monK_all]; exact recd) emits
  -- and has the child
  obtain ⟨qF, hqF, cF⟩ := born (by simp only [Int.ofNat_eq_natCast]; omega)
  obtain ⟨q1', h1', c1⟩ :=
    child_keep (steps_mono h (show q.beginAt + 1 + t + 1 ≤ K + 1 by omega)) hqF (by rw [cF]; rfl)
  rw [h1] at h1'
  cases h1'
  have childEq : q1.child = some tid := by rw [c1, cF]; rfl
  -- so it recorded `waited`
  have post := ((monitor_inv installed ⟨h.take (K + 1), none⟩).good idx q1 h1).1 em1
    (by rw [childEq]; rfl)
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp post.1.2.2.2.1
  obtain ⟨W, x, d, _, tid', lo, _, _, hx, dcall, dwho, dnr, dchild, dres, darg1, darg3, _⟩ :=
    ((recAt_monitor installed ⟨h.take (K + 1), none⟩).1.wit idx q1 h1).waited st hst
  have hx' : (h.take (K + 1))[W]? = some x := hx
  have WK : W < K + 1 := by
    have := (List.getElem?_eq_some_iff.mp hx').1
    rw [List.length_take] at this; omega
  have hW : h[W]? = some x := by rw [← hx']; exact (List.getElem?_take_of_lt WK).symm
  obtain rfl : tid' = tid := Option.some.inj (dchild.symm.trans childEq)
  obtain ⟨qz, hqz, ⟨bz, _, _⟩, _⟩ := (steps_mono h (show K + 1 ≤ h.length by omega)).2.1 idx q1 h1
  rw [monK_all, recd] at hqz
  cases hqz
  refine ⟨W, x, d, ?_, by omega, hW, dcall, dwho, dnr, dres, darg1, darg3⟩
  rcases Nat.lt_trichotomy W (q.beginAt + 1 + t) with lt | eq | gt
  · -- a reap before the fork would give the record a child at the fork
    exfalso
    have wW := Win.down wF (by omega) (Nat.le_of_lt lt)
    obtain ⟨qw, hqw, cw⟩ := (win_wait wW valid hW dcall dwho dnr dres).1 (by simp)
    obtain ⟨qf, hqf, cf⟩ := child_keep (steps_mono h (Nat.le_of_lt lt)) hqw cw
    rw [hqa] at hqf
    cases hqf
    rw [noChild] at cf
    rw [← cf] at cw
    simp at cw
  · exfalso
    subst eq
    rw [eF] at hW
    cases hW
    rw [call] at dcall
    cases dcall
    omega
  · exact gt

/-- In an emitting attempt whose child `tid` was forked at attempt index `t`, a completed PID-1
wait4 before the fork, or after it with no reap of `tid` in between, did not fail. -/
theorem no_failed_wait {h : List Edge} {idx : Nat} {q : Attempt} {tid : Tid} {t : Nat}
    {fork : Edge} {c : Call} (valid : (cutMon h).valid = true)
    (recd : (cutMon h).attempts[idx]? = some q) (later : NoEarlierNext h idx q)
    (emits : q.emittedReply.isSome = true) (forkAt : (attemptEdges ⟨h, none⟩ q)[t]? = some fork)
    (call : fork.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) (big : 0 < tid.val)
    {K : Nat} {x : Edge} {d : Call} {n : Int} (atK : h[K]? = some x) (dcall : x.call = some d)
    (dwho : d.tid = pid1) (dnr : d.nr = 61) (dres : d.result = some n)
    (noReap : ∀ i y, q.beginAt + 1 + t ≤ i → i < K → h[i]? = some y → ¬Reaps tid y) : 0 ≤ n := by
  apply Classical.byContradiction
  intro nonneg
  have neg : n < 0 := by omega
  have inside := (List.getElem?_eq_some_iff.mp atK).1
  have term : isTerminalPhase (monK h (K + 1)).session.phase = true := by
    rw [(monK_snoc atK).2.2.1]
    exact wait_terminal dcall dwho dnr dres (valid_at atK valid) (.inl neg)
  rcases Nat.lt_or_ge K (q.beginAt + 1 + t) with before | after
  · obtain ⟨_, eF⟩ := pos_of forkAt
    obtain ⟨_, live, _, _⟩ := win_fork (win_of_edge recd later forkAt) valid eF call who nr result
    exact live (cls_done_of_terminal
      ((erel_mono h (show K + 1 ≤ q.beginAt + 1 + t by omega)).holds term).1)
  · obtain ⟨W, y, e, lo, hi, atW, ecall, ewho, enr, eres, _, _⟩ :=
      reap_before_terminal valid recd later emits forkAt call who nr result big inside after term
    rcases Nat.lt_or_eq_of_le hi with lt | same
    · exact noReap W y (by omega) lt atW ⟨e, ecall, ewho, enr, eres⟩
    · subst same
      rw [atK] at atW
      cases atW
      rw [dcall] at ecall
      cases ecall
      rw [dres] at eres
      cases eres
      simp only [Int.ofNat_eq_natCast] at neg
      omega

/-- In an emitting attempt whose child `tid` was forked at attempt index `t`, the first PID-1
reap of `tid` after the fork passes `tid` exactly. -/
theorem first_reap_exact {h : List Edge} {idx : Nat} {q : Attempt} {tid : Tid} {t : Nat}
    {fork : Edge} {c : Call} (valid : (cutMon h).valid = true)
    (recd : (cutMon h).attempts[idx]? = some q) (later : NoEarlierNext h idx q)
    (emits : q.emittedReply.isSome = true) (forkAt : (attemptEdges ⟨h, none⟩ q)[t]? = some fork)
    (call : fork.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) (big : 0 < tid.val)
    {t' : Nat} {x : Edge} {d : Call} (atK : (attemptEdges ⟨h, none⟩ q)[t']? = some x)
    (after : t < t') (dcall : x.call = some d) (dwho : d.tid = pid1) (dnr : d.nr = 61)
    (dres : d.result = some (Int.ofNat tid.val))
    (noReap : ∀ i y, q.beginAt + 1 + t ≤ i → i < q.beginAt + 1 + t' → h[i]? = some y → ¬Reaps tid y) :
    d.args.arg1 = BitVec.ofNat 64 tid.val ∧ d.args.arg3 = 0 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_, atK'⟩ := pos_of atK
  have inside := (List.getElem?_eq_some_iff.mp atK').1
  have act := (window_active (win_of_edge recd later atK)).1
  obtain ⟨_, eF⟩ := pos_of forkAt
  obtain ⟨_, _, _, born⟩ := win_fork (win_of_edge recd later forkAt) valid eF call who nr result
  obtain ⟨qF, hqF, cF⟩ := born (by simp only [Int.ofNat_eq_natCast]; omega)
  obtain ⟨qk, hqk, ck⟩ :=
    child_keep (steps_mono h (show q.beginAt + 1 + t + 1 ≤ q.beginAt + 1 + t' by omega)) hqF
      (by rw [cF]; rfl)
  have term : isTerminalPhase (monK h (q.beginAt + 1 + t' + 1)).session.phase = true := by
    rw [(monK_snoc atK').2.2.1]
    refine wait_terminal dcall dwho dnr dres (valid_at atK' valid) (.inr fun i qa ai hqa => ?_)
    rw [act] at ai
    cases ai
    rw [hqk] at hqa
    cases hqa
    exact ⟨tid, by rw [ck, cF]; rfl, fun ⟨_, a1, a3⟩ => bad ⟨a1, a3⟩⟩
  obtain ⟨W, y, e, lo, hi, atW, ecall, ewho, enr, eres, earg1, earg3⟩ :=
    reap_before_terminal valid recd later emits forkAt call who nr result big inside (by omega) term
  rcases Nat.lt_or_eq_of_le hi with lt | same
  · exact noReap W y (by omega) lt atW ⟨e, ecall, ewho, enr, eres⟩
  · subst same
    rw [atK'] at atW
    cases atW
    rw [dcall] at ecall
    cases ecall
    exact bad ⟨earg1, earg3⟩

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
