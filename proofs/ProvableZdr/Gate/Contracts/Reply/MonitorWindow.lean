import ProvableZdr.Gate.Contracts.Reply.MonitorAct
import ProvableZdr.Gate.Contracts.Reply.LoadKey
import ProvableZdr.Gate.Contracts.Reply.Complete
import ProvableZdr.Gate.Contracts.Attempt.History

/-! An attempt's window on the trace: the edges after it began, up to its recorded
finish and up to the begin of any later attempt. In that window the attempt is the
active one. Each PID-1 fork, wait4 and kill there meets this attempt: a kill needs a
child and no earlier kill; a fork needs no child and a FORKING session; a completed
wait4 needs a child or ends the session. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser
open ProvableZdr.Gate.Contracts.Attempt (requestStep_def modifyAttempt_get modifyAttempt_session modifyAttempt_active
  advance_def pause_def reading_def step_eq_advance recAt_monitor)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-! ### Attempt records across edges -/

def Steps (a x : Monitor) : Prop :=
  a.attempts.size ≤ x.attempts.size ∧
  (∀ j q, a.attempts[j]? = some q → ∃ q', x.attempts[j]? = some q' ∧ AttStep q q' ∧ (a.active ≠ some j → q' = q)) ∧
  (∀ j, x.active = some j → a.active = some j ∨ a.attempts.size ≤ j)

theorem Steps.refl (a : Monitor) : Steps a a :=
  ⟨Nat.le_refl _, fun _ q h => ⟨q, h, AttStep.refl q, fun _ => rfl⟩, fun _ h => .inl h⟩

theorem Steps.trans {a b x : Monitor} (r : Steps a b) (s : Steps b x) : Steps a x := by
  obtain ⟨z1, k1, act1⟩ := r
  obtain ⟨z2, k2, act2⟩ := s
  refine ⟨Nat.le_trans z1 z2, fun j q h => ?_, fun j xj => ?_⟩
  · obtain ⟨q1, h1, s1, f1⟩ := k1 j q h
    obtain ⟨q2, h2, s2, f2⟩ := k2 j q1 h1
    refine ⟨q2, h2, s1.trans s2, fun na => ?_⟩
    have nb : b.active ≠ some j := by
      intro bj
      rcases act1 j bj with aj | big
      · exact na aj
      · exact absurd (Array.getElem?_eq_some_iff.mp h).1 (by omega)
    rw [f2 nb, f1 na]
  · rcases act2 j xj with bj | big
    · exact act1 j bj
    · exact .inr (Nat.le_trans z1 big)

theorem Rel.steps {a x : Monitor} (r : Rel a x) : Steps a x := ⟨r.2.1, r.2.2.1, r.2.2.2.1⟩

/-- The monitor after the first `k` edges. -/
abbrev monK (h : List Edge) (k : Nat) : Monitor := cutMon (h.take k)

theorem cutMon_snoc (h : List Edge) (e : Edge) :
    (cutMon (h ++ [e])).attempts = (observe installed (cutMon h) e).attempts ∧
    (cutMon (h ++ [e])).active = (observe installed (cutMon h) e).active ∧
    (cutMon (h ++ [e])).session = (observe installed (cutMon h) e).session ∧
    (cutMon (h ++ [e])).valid = (observe installed (cutMon h) e).valid := by
  simp [cutMon, monitor, List.foldl_append]

theorem cutMon_pos (h : List Edge) : (cutMon h).pos = h.length := (recAt_monitor installed ⟨h, none⟩).2

theorem take_succ_of {h : List Edge} {k : Nat} {e : Edge} (he : h[k]? = some e) :
    h.take (k+1) = h.take k ++ [e] := by
  rw [List.take_add_one, he]; rfl

theorem monK_snoc {h : List Edge} {k : Nat} {e : Edge} (he : h[k]? = some e) :
    (monK h (k+1)).attempts = (observe installed (monK h k) e).attempts ∧
    (monK h (k+1)).active = (observe installed (monK h k) e).active ∧
    (monK h (k+1)).session = (observe installed (monK h k) e).session ∧
    (monK h (k+1)).valid = (observe installed (monK h k) e).valid := by
  simp only [monK]; rw [take_succ_of he]; exact cutMon_snoc _ e

theorem monK_pos {h : List Edge} {k : Nat} (le : k ≤ h.length) : (monK h k).pos = k := by
  simp only [monK]; rw [cutMon_pos, List.length_take]; omega

theorem monK_all (h : List Edge) : monK h h.length = cutMon h := by simp [monK]

theorem steps_edge {h : List Edge} {k : Nat} {e : Edge} (he : h[k]? = some e) : Steps (monK h k) (monK h (k+1)) := by
  obtain ⟨att, act, -⟩ := monK_snoc he
  have r := (observe_rel installed (monK h k) e).steps
  unfold Steps at *
  rw [att, act]; exact r

theorem steps_mono (h : List Edge) {k k' : Nat} (le : k ≤ k') : Steps (monK h k) (monK h k') := by
  induction k' with
  | zero => obtain rfl : k = 0 := by omega
            exact Steps.refl _
  | succ n ih =>
    by_cases hk : k = n + 1
    · subst hk; exact Steps.refl _
    · rcases Nat.lt_or_ge n h.length with lt | ge
      · exact (ih (by omega)).trans (steps_edge (List.getElem?_eq_getElem lt))
      · have same : h.take (n+1) = h.take n := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        show Steps _ (cutMon (h.take (n+1)))
        rw [same]; exact ih (by omega)

theorem valid_at {h : List Edge} {k : Nat} {e : Edge} (he : h[k]? = some e) (valid : (cutMon h).valid = true) :
    (observe installed (monK h k) e).valid = true := by
  rw [← (monK_snoc he).2.2.2]
  have := valid_prefix (m := installed) (pre := h.take (k+1)) (suffix := h.drop (k+1))
  rw [List.take_append_drop] at this
  exact this valid

theorem nsm_quiet {e : Edge} {c : Call} (hc : e.call = some c) (nr : c.nr ≠ 16) :
    (installed.nsm.observe e).2 = [] := by
  cases hr : (installed.nsm.observe e).2 with
  | nil => rfl
  | cons r rs =>
    obtain ⟨_, _, _, _, c', _, _, hc', _, n16, _⟩ := nsm_reply_facts (e := e) (by rw [hr]; simp)
    rw [hc] at hc'; cases hc'
    exact absurd n16 nr

/-! ### One PID-1 fork, wait4 or kill edge -/

theorem at_call {a : Monitor} {e : Edge} {c : Call} (hc : e.call = some c) (who : c.tid = pid1)
    (hnr : c.nr = 57 ∨ c.nr = 61 ∨ c.nr = 62) (valid : (observe installed a e).valid = true) :
    ∃ b i qb qa, Rel a b ∧ b.active = some i ∧ b.attempts[i]? = some qb ∧ a.active = some i ∧
      a.attempts[i]? = some qa ∧ qb.child = qa.child ∧ qb.kill = qa.kill ∧ b.session = a.session ∧
      (c.nr = 62 → qb.kill = none ∧ qb.child.isSome = true) ∧
      ((c.result = none ∧ observe installed a e = b) ∨
        ∃ n, c.result = some n ∧ observe installed a e = RequestStep b qb e c n) := by
  have hnr' : (c.nr == 57 || c.nr == 293 || c.nr == 61 || c.nr == 62) = true := by
    rcases hnr with h | h | h <;> simp [h]
  rcases observe_call_gen installed a e hc who hnr' with bad | ⟨b, i, qb, hb, act, hq, guard, res⟩
  · rw [bad] at valid; cases valid
  have quiet := hb.quiet (nsm_quiet hc (by rcases hnr with h | h | h <;> omega))
  have lt : i < a.attempts.size := quiet.1 ▸ (Array.getElem?_eq_some_iff.mp hq).1
  have aact : a.active = some i := (hb.1.2.2.2.1 i act).resolve_right (by omega)
  rcases hb.2.1.2 i qb hq with ⟨qa, ha, ch, kl⟩ | ⟨le, _, _⟩
  · exact ⟨b, i, qb, qa, hb.1, act, hq, aact, ha, ch, kl, quiet.2, guard, res⟩
  · omega

theorem kill_mod {b : Monitor} {f : Attempt → Attempt} {i : Nat} {q : Attempt} {n : Int}
    (act : b.active = some i) (hq : b.attempts[i]? = some q) (hf : (f q).kill = some n) :
    ∃ q', (ModifyAttempt b f).attempts[i]? = some q' ∧ q'.kill = some n :=
  ⟨f q, by rw [modifyAttempt_get, if_pos act, hq]; rfl, hf⟩

theorem kill_after {y x : Monitor} {i : Nat} {n : Int} (r : Rel y x)
    (hy : ∃ q, y.attempts[i]? = some q ∧ q.kill = some n) : ∃ q', x.attempts[i]? = some q' ∧ q'.kill = some n := by
  obtain ⟨q, hq, k⟩ := hy
  obtain ⟨q', hq', ⟨_, _, kk⟩, _⟩ := r.2.2.1 i q hq
  exact ⟨q', hq', (kk (by rw [k]; rfl)).trans k⟩

theorem child_mod {b : Monitor} {f : Attempt → Attempt} {i : Nat} {q : Attempt} {t : Tid}
    (act : b.active = some i) (hq : b.attempts[i]? = some q) (hf : (f q).child = some t) :
    ∃ q', (ModifyAttempt b f).attempts[i]? = some q' ∧ q'.child = some t :=
  ⟨f q, by rw [modifyAttempt_get, if_pos act, hq]; rfl, hf⟩

theorem child_after {y x : Monitor} {i : Nat} {t : Tid} (r : Rel y x)
    (hy : ∃ q, y.attempts[i]? = some q ∧ q.child = some t) : ∃ q', x.attempts[i]? = some q' ∧ q'.child = some t := by
  obtain ⟨q, hq, k⟩ := hy
  obtain ⟨q', hq', ⟨_, kk, _⟩, _⟩ := r.2.2.1 i q hq
  exact ⟨q', hq', (kk (by rw [k]; rfl)).trans k⟩

/-- A completed PID-1 kill records its result on the active attempt. -/
theorem kill_req {b : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int} {i : Nat}
    (h62 : c.nr = 62) (act : b.active = some i) (hq : b.attempts[i]? = some q) :
    (RequestStep b q e c n).valid = true →
      ∃ q', (RequestStep b q e c n).attempts[i]? = some q' ∧ q'.kill = some n := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | (intro v; simp at v; done)
    | (intro _; exact kill_after (rel_feed _ _) (kill_after (rel_fields rfl rfl rfl) (kill_mod act hq rfl)))
    | (intro _; exact kill_mod act hq rfl)
    | (exfalso; simp_all; done)
    | (intro _; exfalso; simp_all; done)
    | skip
  all_goals fail "leaf"

theorem fork_leaf {b : Monitor} {q : Attempt} {i : Nat} {n : Int} {x : Monitor} {ks i' ka ra}
    (act : b.active = some i) (hq : b.attempts[i]? = some q)
    (ph : b.session.phase = .forking ks i' ka ra)
    (g : ¬ ((n == 0 || q.t.isNone || q.child.isSome) = true))
    (eff : 0 < n → ∃ q', x.attempts[i]? = some q' ∧ q'.child = some ⟨n.toNat⟩) :
    n ≠ 0 ∧ q.child = none ∧ (∃ ks i' ka ra, b.session.phase = .forking ks i' ka ra) ∧
      (0 < n → ∃ q', x.attempts[i]? = some q' ∧ q'.child = some ⟨n.toNat⟩) := by
  simp only [Bool.or_eq_true, beq_iff_eq, not_or, Option.isSome_eq_false_iff, Bool.not_eq_true,
    Option.isNone_eq_false_iff] at g
  refine ⟨g.1.1, ?_, ⟨ks, i', ka, ra, ph⟩, eff⟩
  cases hc : q.child with
  | none => rfl
  | some _ => rw [hc] at g; simp at g

/-- A completed PID-1 fork needs no child yet and a FORKING session; a positive result
becomes the active attempt's child. -/
theorem fork_req {b : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int} {i : Nat}
    (h57 : c.nr = 57) (act : b.active = some i) (hq : b.attempts[i]? = some q) :
    (RequestStep b q e c n).valid = true →
      n ≠ 0 ∧ q.child = none ∧ (∃ ks i' ka ra, b.session.phase = .forking ks i' ka ra) ∧
      (0 < n → ∃ q', (RequestStep b q e c n).attempts[i]? = some q' ∧ q'.child = some ⟨n.toNat⟩) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | (intro v; simp at v; done)
    | (intro _; apply fork_leaf act hq ‹_› ‹_›
       intro pos
       first
         | exact child_after (rel_feed _ _) (child_mod act hq rfl)
         | (exfalso; omega))
    | (exfalso; simp_all; done)
    | (intro _; exfalso; simp_all; done)
    | skip
  all_goals fail "leaf"

theorem step_waitError_done (s : Session) : cls (step s .waitError).phase = .done := by
  have adv : (Adv s .waitError).phase = .truncating ∨ (Adv s .waitError).phase = .retryTruncate ∨
      (Adv s .waitError).phase = .paused := by
    rw [advance_def]
    cases h : s.phase <;> simp only [h, pause_def, true_or, or_true]
  have quiet : Reading (Adv s .waitError).phase = false := by
    rcases adv with h | h | h <;> rw [h] <;> simp [reading_def]
  rw [step_eq_advance _ _ quiet]
  rcases adv with h | h | h <;> rw [h] <;> rfl

/-- A completed PID-1 wait4 that failed ends the session; one that returned needs a child. -/
theorem wait_req {b : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int}
    (h61 : c.nr = 61) :
    (RequestStep b q e c n).valid = true →
      (n < 0 → cls (RequestStep b q e c n).session.phase = .done) ∧ (0 ≤ n → q.child.isSome = true) := by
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
    | (intro _; refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
       rw [(feed_eff _ _).1, modifyAttempt_session]; exact step_waitError_done _)
    | (intro _; refine ⟨fun h => absurd h ‹_›, fun _ => by simp [‹q.child = _›]⟩)
    | (exfalso; simp_all; done)
    | (intro _; exfalso; simp_all; done)
    | skip
  all_goals fail "leaf"

/-! ### The window -/

theorem kept_congr {x y : Monitor} {j p : Nat} (att : y.attempts = x.attempts) (act : y.active = x.active)
    (k : Kept x j p) : Kept y j p := by
  unfold Kept at *; rw [att, act]; exact k

/-- Edge position `k` lies in the window of attempt `idx` (record `q`) of the whole trace:
after its begin, no later than its recorded finish or the begin of a later attempt. -/
structure Win (h : List Edge) (idx : Nat) (q : Attempt) (k : Nat) : Prop where
  recd : (cutMon h).attempts[idx]? = some q
  lo : q.beginAt < k
  hi : k ≤ h.length
  fin : ∀ f, q.finishAt = some f → k ≤ f
  nxt : ∀ j q', idx < j → (cutMon h).attempts[j]? = some q' → k ≤ q'.beginAt

theorem Win.down {h idx q k k'} (w : Win h idx q k) (lo : q.beginAt < k') (le : k' ≤ k) : Win h idx q k' :=
  ⟨w.recd, lo, by have := w.hi; omega, fun f hf => by have := w.fin f hf; omega,
    fun j q' lt hq' => by have := w.nxt j q' lt hq'; omega⟩

theorem kept_window {h : List Edge} {idx : Nat} {q : Attempt} {t : Nat} (w : Win h idx q (t+1))
    (kept : Kept (monK h (t+1)) idx t) : (monK h (t+1)).active = some idx := by
  have steps := steps_mono h w.hi
  rw [monK_all] at steps
  rcases kept with a | ⟨na, ⟨q1, h1, f1⟩ | ⟨j', q2, lt, h2, b2⟩⟩
  · exact a
  · obtain ⟨q', hq', _, same⟩ := steps.2.1 idx q1 h1
    have e1 : q = q' := Option.some.inj (w.recd.symm.trans hq')
    have := w.fin t (by rw [e1, same na]; exact f1)
    omega
  · obtain ⟨q', hq', ⟨b', _, _⟩, _⟩ := steps.2.1 j' q2 h2
    have := w.nxt j' q' lt hq'
    omega

/-- In its window, the attempt is the active one. -/
theorem window_active {h : List Edge} {idx : Nat} {q : Attempt} {k : Nat} (w : Win h idx q k) :
    (monK h k).active = some idx ∧ idx < (monK h k).attempts.size := by
  have top : idx < (monK h h.length).attempts.size := by
    rw [monK_all]; exact (Array.getElem?_eq_some_iff.mp w.recd).1
  have first : ∀ n, idx < (monK h n).attempts.size → ∃ p, p < n ∧ (monK h p).attempts.size ≤ idx ∧
      idx < (monK h (p+1)).attempts.size := by
    intro n
    induction n with
    | zero => intro hz; simp [monK, cutMon, monitor] at hz
    | succ n ih =>
      intro hs
      by_cases hn : idx < (monK h n).attempts.size
      · obtain ⟨p, lt, r⟩ := ih hn; exact ⟨p, by omega, r⟩
      · exact ⟨n, by omega, by omega, hs⟩
  obtain ⟨p, plt, pre, post⟩ := first _ top
  obtain ⟨e, he⟩ : ∃ e, h[p]? = some e := ⟨_, List.getElem?_eq_getElem plt⟩
  obtain ⟨att, act, -⟩ := monK_snoc he
  have ar := observe_arel installed (monK h p) e
  have pos := monK_pos (h := h) (k := p) (by omega)
  have final := steps_mono h (show p + 1 ≤ h.length by omega)
  rw [monK_all] at final
  obtain ⟨qx, hx⟩ : ∃ qx, (monK h (p+1)).attempts[idx]? = some qx := ⟨_, Array.getElem?_eq_getElem post⟩
  have beg : q.beginAt = p := by
    have b0 : qx.beginAt = (monK h p).pos := ar.1.2.2.2.2 idx qx pre (by rw [← att]; exact hx)
    obtain ⟨qf, hf, ⟨bf, _, _⟩, _⟩ := final.2.1 idx qx hx
    rw [Option.some.inj (w.recd.symm.trans hf), bf, b0, pos]
  have wlo := w.lo
  have whi := w.hi
  have base : (monK h (p+1)).active = some idx := by
    apply kept_window (w.down (by omega) (by omega))
    apply kept_congr att act
    have kp := ar.2.2 idx pre (by rw [← att]; exact post)
    rwa [pos] at kp
  have grow : ∀ t, p + 1 ≤ t → t ≤ k → (monK h t).active = some idx ∧ idx < (monK h t).attempts.size := by
    intro t lo hi
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht : t = p
      · subst ht; exact ⟨base, post⟩
      · obtain ⟨ia, isz⟩ := ih (by omega) (by omega)
        obtain ⟨e', he'⟩ : ∃ e', h[t]? = some e' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨att', act', -⟩ := monK_snoc he'
        have ar' := observe_arel installed (monK h t) e'
        have pos' := monK_pos (h := h) (k := t) (by omega)
        refine ⟨kept_window (w.down (by omega) hi) ?_, ?_⟩
        · apply kept_congr att' act'
          have kp := ar'.2.1 idx ia isz
          rwa [pos'] at kp
        · have := (steps_edge he').1; omega
  exact grow k (by omega) (Nat.le_refl _)

/-! ### Edges in the window -/

theorem win_kill {h : List Edge} {idx : Nat} {q : Attempt} {k : Nat} {e : Edge} {c : Call}
    (w : Win h idx q k) (valid : (cutMon h).valid = true) (he : h[k]? = some e) (hc : e.call = some c)
    (who : c.tid = pid1) (h62 : c.nr = 62) :
    ∃ qa, (monK h k).attempts[idx]? = some qa ∧ qa.kill = none ∧ qa.child.isSome = true ∧
      ∀ n, c.result = some n → ∃ q', (monK h (k+1)).attempts[idx]? = some q' ∧ q'.kill = some n := by
  have act := (window_active w).1
  have v := valid_at he valid
  obtain ⟨b, i, qb, qa, _, bact, hqb, aact, hqa, ch, kl, _, guard, res⟩ := at_call hc who (.inr (.inr h62)) v
  rw [act] at aact; cases aact
  obtain ⟨kn, cs⟩ := guard h62
  refine ⟨qa, hqa, by rw [← kl]; exact kn, by rw [← ch]; exact cs, fun n hn => ?_⟩
  rcases res with ⟨hr, _⟩ | ⟨n', hr, eq⟩
  · rw [hn] at hr; cases hr
  · rw [hn] at hr; cases hr
    rw [(monK_snoc he).1, eq]
    exact kill_req h62 bact hqb (eq ▸ v)

theorem win_fork {h : List Edge} {idx : Nat} {q : Attempt} {k : Nat} {e : Edge} {c : Call} {n : Int}
    (w : Win h idx q k) (valid : (cutMon h).valid = true) (he : h[k]? = some e) (hc : e.call = some c)
    (who : c.tid = pid1) (h57 : c.nr = 57) (hn : c.result = some n) :
    (∃ qa, (monK h k).attempts[idx]? = some qa ∧ qa.child = none) ∧ cls (monK h k).session.phase ≠ .done ∧
      n ≠ 0 ∧ (0 < n → ∃ q', (monK h (k+1)).attempts[idx]? = some q' ∧ q'.child = some ⟨n.toNat⟩) := by
  have act := (window_active w).1
  have v := valid_at he valid
  obtain ⟨b, i, qb, qa, _, bact, hqb, aact, hqa, ch, _, ses, _, res⟩ := at_call hc who (.inl h57) v
  rw [act] at aact; cases aact
  rcases res with ⟨hr, _⟩ | ⟨n', hr, eq⟩
  · rw [hn] at hr; cases hr
  rw [hn] at hr; cases hr
  obtain ⟨nz, cn, ⟨ks, i', ka, ra, ph⟩, eff⟩ := fork_req h57 bact hqb (eq ▸ v)
  refine ⟨⟨qa, hqa, by rw [← ch]; exact cn⟩, ?_, nz, fun pos => ?_⟩
  · rw [← ses, ph]; intro d; cases d
  · rw [(monK_snoc he).1, eq]; exact eff pos

theorem win_wait {h : List Edge} {idx : Nat} {q : Attempt} {k : Nat} {e : Edge} {c : Call} {n : Int}
    (w : Win h idx q k) (valid : (cutMon h).valid = true) (he : h[k]? = some e) (hc : e.call = some c)
    (who : c.tid = pid1) (h61 : c.nr = 61) (hn : c.result = some n) :
    (0 ≤ n → ∃ qa, (monK h k).attempts[idx]? = some qa ∧ qa.child.isSome = true) ∧
      (n < 0 → cls (monK h (k+1)).session.phase = .done) := by
  have act := (window_active w).1
  have v := valid_at he valid
  obtain ⟨b, i, qb, qa, _, bact, hqb, aact, hqa, ch, _, _, _, res⟩ := at_call hc who (.inr (.inl h61)) v
  rw [act] at aact; cases aact
  rcases res with ⟨hr, _⟩ | ⟨n', hr, eq⟩
  · rw [hn] at hr; cases hr
  rw [hn] at hr; cases hr
  obtain ⟨neg, nonneg⟩ := wait_req h61 (eq ▸ v)
  refine ⟨fun nn => ⟨qa, hqa, by rw [← ch]; exact nonneg nn⟩, fun ng => ?_⟩
  rw [(monK_snoc he).2.2.1, eq]; exact neg ng

theorem child_keep {a x : Monitor} (s : Steps a x) {j : Nat} {q : Attempt} (hq : a.attempts[j]? = some q)
    (hs : q.child.isSome = true) : ∃ q', x.attempts[j]? = some q' ∧ q'.child = q.child := by
  obtain ⟨q', hq', ⟨_, kc, _⟩, _⟩ := s.2.1 j q hq
  exact ⟨q', hq', kc hs⟩

theorem kill_keep {a x : Monitor} (s : Steps a x) {j : Nat} {q : Attempt} (hq : a.attempts[j]? = some q)
    (hs : q.kill.isSome = true) : ∃ q', x.attempts[j]? = some q' ∧ q'.kill = q.kill := by
  obtain ⟨q', hq', ⟨_, _, kk⟩, _⟩ := s.2.1 j q hq
  exact ⟨q', hq', kk hs⟩

theorem done_mono (h : List Edge) {k k' : Nat} (le : k ≤ k') (d : cls (monK h k).session.phase = .done) :
    cls (monK h k').session.phase = .done := by
  induction k' with
  | zero => obtain rfl : k = 0 := by omega
            exact d
  | succ n ih =>
    by_cases hk : k = n + 1
    · subst hk; exact d
    · rcases Nat.lt_or_ge n h.length with lt | ge
      · have he := List.getElem?_eq_getElem lt
        rw [(monK_snoc he).2.2.1]
        obtain ⟨ins, eqS, -⟩ := observe_shape (monK h n) h[n]
        rw [eqS]; exact fold_done ins (ih (by omega))
      · have same : h.take (n+1) = h.take n := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        show cls (cutMon (h.take (n+1))).session.phase = .done
        rw [same]; exact ih (by omega)

end ProvableZdr.Gate.Contracts.Reply
