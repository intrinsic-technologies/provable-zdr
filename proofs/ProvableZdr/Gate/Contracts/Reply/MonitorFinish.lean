import ProvableZdr.Gate.Contracts.Reply.ForkWindow

/-! Where a recorded finish comes from: a finish is recorded only on the attempt active
at that edge, with that edge's position; and the active attempt is always the last one.
So once an attempt's finish is recorded, no later attempt began before it
(`NoEarlierNext`). -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser
open ProvableZdr.Gate.Contracts.Attempt (inv_forIn inv_bind_forIn feed_def modifyAttempt_def requestStep_def fileStep_def
  modifyAttempt_session modifyAttempt_active modifyAttempt_get modifyAttempt_pos)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- The active attempt is the last one. -/
def Last (a : Monitor) : Prop := ∀ i, a.active = some i → i + 1 = a.attempts.size

/-- A finish new in `x` was recorded at `a`'s position, on the attempt active at `a` or a new one. -/
def FinRel (a x : Monitor) : Prop :=
  ∀ j q', x.attempts[j]? = some q' → ∀ f, q'.finishAt = some f →
    (∃ q, a.attempts[j]? = some q ∧ q.finishAt = some f) ∨ (f = a.pos ∧ (a.active = some j ∨ a.attempts.size ≤ j))

def CRel (a x : Monitor) : Prop := Rel a x ∧ FinRel a x ∧ (Last a → Last x)

theorem CRel.refl (a : Monitor) : CRel a a :=
  ⟨Rel.refl a, fun j q' h f hf => .inl ⟨q', h, hf⟩, id⟩

theorem CRel.trans {a b x : Monitor} (r : CRel a b) (s : CRel b x) : CRel a x := by
  refine ⟨r.1.trans s.1, fun j q'' hx f hf => ?_, fun l => s.2.2 (r.2.2 l)⟩
  rcases s.2.1 j q'' hx f hf with ⟨qb, hb, fb⟩ | ⟨fp, act⟩
  · exact r.2.1 j qb hb f fb
  · refine .inr ⟨fp.trans r.1.1, ?_⟩
    rcases act with ba | big
    · exact r.1.2.2.2.1 j ba
    · exact .inr (Nat.le_trans r.1.2.1 big)

theorem c_fields {a x : Monitor} (att : x.attempts = a.attempts) (act : x.active = a.active)
    (pos : x.pos = a.pos) : CRel a x := by
  refine ⟨rel_fields att act pos, fun j q' h f hf => .inl ⟨q', by rw [← att]; exact h, hf⟩, fun l i hi => ?_⟩
  rw [att]; exact l i (by rw [← act]; exact hi)

theorem c_modify {a : Monitor} {f : Attempt → Attempt}
    (hf : ∀ j q, a.active = some j → a.attempts[j]? = some q → AttStep q (f q))
    (hfin : ∀ q, (f q).finishAt = q.finishAt) : CRel a (ModifyAttempt a f) := by
  refine ⟨rel_modify hf, fun j q' h fv hv => ?_, fun l i hi => ?_⟩
  · rw [modifyAttempt_get] at h
    split at h
    · cases hq : a.attempts[j]? with
      | none => rw [hq] at h; cases h
      | some q => rw [hq] at h; cases h; exact .inl ⟨q, rfl, by rw [← hfin q]; exact hv⟩
    · exact .inl ⟨q', h, hv⟩
  · rw [modifyAttempt_size]; exact l i (by rw [← modifyAttempt_active a f]; exact hi)

theorem c_push {a : Monitor} {x : Monitor} {i : Nat} (pos : x.pos = a.pos)
    (att : x.attempts = a.attempts.push {beginAt := a.pos}) (act : x.active = some i) (hi : i = a.attempts.size) :
    CRel a x := by
  refine ⟨rel_push pos att act hi, fun j q' h f hf => ?_, fun _ i' hi' => ?_⟩
  · rw [att, Array.getElem?_push] at h
    split at h
    · cases h; cases hf
    · exact .inl ⟨q', h, hf⟩
  · rw [act] at hi'; cases hi'; rw [att]; simp [hi]

theorem c_finish {a x b : Monitor} {f : Attempt → Attempt}
    (att : x.attempts = (ModifyAttempt b f).attempts) (hb_att : b.attempts = a.attempts)
    (hb_act : b.active = a.active) (hb_pos : b.pos = a.pos) (hf : ∀ q, AttStep q (f q))
    (hfin : ∀ q, (f q).finishAt = some a.pos)
    (pos : x.pos = a.pos) (act : x.active = none ∨ x.active = a.active) : CRel a x := by
  refine ⟨rel_finish att hb_att hb_act hb_pos hf pos act, fun j q' h fv hv => ?_, fun l i hi => ?_⟩
  · rw [att, modifyAttempt_get, hb_att] at h
    split at h
    · rename_i bj
      cases hq : a.attempts[j]? with
      | none => rw [hq] at h; cases h
      | some q =>
        rw [hq] at h; cases h
        rw [hfin q] at hv; cases hv
        exact .inr ⟨rfl, .inl (hb_act ▸ bj)⟩
    · exact .inl ⟨q', h, hv⟩
  · rcases act with n | e
    · rw [n] at hi; cases hi
    · rw [att, modifyAttempt_size, hb_att]; exact l i (e ▸ hi)

theorem c_feed (a : Monitor) (input : Input) : CRel a (Feed a input) := by
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact c_fields rfl rfl rfl
    | exact c_push rfl rfl rfl rfl
    | exact c_push (modifyAttempt_pos _ _) rfl rfl (by simp_all)
    | exact c_push rfl rfl rfl (by simp_all)
    | exact c_finish rfl rfl rfl rfl (fun q => ⟨rfl, fun _ => rfl, fun _ => rfl⟩) (fun q => rfl)
        (modifyAttempt_pos _ _) (.inl rfl)
    | exact c_finish rfl rfl rfl rfl (fun q => ⟨rfl, fun _ => rfl, fun _ => rfl⟩) (fun q => rfl)
        (modifyAttempt_pos _ _) (.inr (modifyAttempt_active _ _))
    | skip
  all_goals fail "leaf"

theorem requestStep_c (a : Monitor) (q : Attempt) (e : Edge) (c : Call) (n : Int)
    (hq : ∀ i, a.active = some i → a.attempts[i]? = some q) : CRel a (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact CRel.refl _
    | exact c_fields rfl rfl rfl
    | exact c_feed _ _
    | exact (c_fields rfl rfl rfl).trans (c_feed _ _)
    | exact c_modify (by attstep_tac hq) (by intro _; rfl)
    | exact (c_modify (by attstep_tac hq) (by intro _; rfl)).trans (c_feed _ _)
    | exact (c_modify (by attstep_tac hq) (by intro _; rfl)).trans ((c_fields rfl rfl rfl).trans (c_feed _ _))
    | skip
  all_goals fail "leaf"

theorem fileStep_c (a : Monitor) (e : Edge) (c : Call) (n : Int) : CRel a (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact CRel.refl _
    | exact c_fields rfl rfl rfl
    | exact c_feed _ _
    | exact (c_fields rfl rfl rfl).trans (c_feed _ _)
    | exact (c_fields rfl rfl rfl).trans ((c_fields rfl rfl rfl).trans (c_feed _ _))
    | skip
  all_goals fail "leaf"

theorem acceptBytes_c (a : Monitor) (bs : ByteArray) : CRel a (acceptBytes a bs) := by
  unfold acceptBytes
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact CRel.refl _
    | exact c_fields rfl rfl rfl
    | exact (c_fields rfl rfl rfl).trans (c_modify (fun j q _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩) (by intro _; rfl))
    | exact c_modify (fun j q _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩) (by intro _; rfl)
    | skip
  all_goals fail "leaf"

macro "c_leaf" : tactic => `(tactic| first
  | assumption
  | (refine CRel.trans ?_ (c_fields rfl rfl rfl); assumption)
  | (refine CRel.trans ?_ (c_feed _ _); assumption)
  | (refine CRel.trans ?_ ((c_fields rfl rfl rfl).trans (c_feed _ _)); assumption)
  | (refine CRel.trans ?_ (acceptBytes_c _ _); assumption)
  | (refine CRel.trans ?_ (fileStep_c _ _ _ _); assumption)
  | (refine CRel.trans ?_ (requestStep_c _ _ _ _ _ ?_); assumption; (intro i' h'; simp_all))
  | (refine CRel.trans ?_ ((c_feed _ _).trans ((c_fields rfl rfl rfl).trans (c_feed _ _))); assumption)
  | (refine CRel.trans ?_ ((c_fields rfl rfl rfl).trans ((c_fields rfl rfl rfl).trans (c_feed _ _))); assumption))

theorem observe_c (m : Model) (a : Monitor) (e : Edge) : CRel a (observe m a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ (CRel.refl a) ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals c_leaf
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.trans (c_feed b' (.nsm raw))
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | c_leaf
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.trans (c_fields rfl rfl rfl))
      · exact hJ _ _ hb

theorem last_all (h : List Edge) : ∀ k, Last (monK h k) := by
  intro k
  induction k with
  | zero => intro i hi; simp [monK, cutMon, monitor] at hi
  | succ n ih =>
    rcases Nat.lt_or_ge n h.length with lt | ge
    · have he := List.getElem?_eq_getElem lt
      obtain ⟨att, act, -⟩ := monK_snoc he
      have l := (observe_c installed (monK h n) h[n]).2.2 ih
      intro i hi
      rw [att]; exact l i (by rw [← act]; exact hi)
    · have same : h.take (n+1) = h.take n := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      show Last (cutMon (h.take (n+1)))
      rw [same]; exact ih

/-- A recorded finish `f` was recorded at edge `f`, on the attempt then active (or new at that edge). -/
theorem finish_at {h : List Edge} {idx : Nat} {q : Attempt} {f : Nat}
    (recd : (cutMon h).attempts[idx]? = some q) (fin : q.finishAt = some f) :
    f < h.length ∧ ((monK h f).active = some idx ∨ (monK h f).attempts.size ≤ idx) := by
  have first : ∀ n, (∃ qt, (monK h n).attempts[idx]? = some qt ∧ qt.finishAt = some f) →
      ∃ t, t < n ∧ (¬ ∃ qt, (monK h t).attempts[idx]? = some qt ∧ qt.finishAt = some f) ∧
        ∃ qt, (monK h (t+1)).attempts[idx]? = some qt ∧ qt.finishAt = some f := by
    intro n
    induction n with
    | zero => intro ⟨qt, hq, _⟩; simp [monK, cutMon, monitor] at hq
    | succ n ih =>
      intro g
      by_cases gn : ∃ qt, (monK h n).attempts[idx]? = some qt ∧ qt.finishAt = some f
      · obtain ⟨t, lt, r⟩ := ih gn; exact ⟨t, by omega, r⟩
      · exact ⟨n, by omega, gn, g⟩
  obtain ⟨t, lt, not_, qt, hqt, ft⟩ := first h.length ⟨q, by rw [monK_all]; exact recd, fin⟩
  have he := List.getElem?_eq_getElem lt
  obtain ⟨att, act, -⟩ := monK_snoc he
  have fr := (observe_c installed (monK h t) h[t]).2.1 idx qt (by rw [← att]; exact hqt) f ft
  rcases fr with old | ⟨fp, a⟩
  · exact (not_ old).elim
  · rw [monK_pos (by omega)] at fp
    subst fp
    exact ⟨lt, a⟩

/-- Attempt `j` was created at edge `beginAt`. -/
theorem created {h : List Edge} {j : Nat} {q' : Attempt} (recd : (cutMon h).attempts[j]? = some q') :
    q'.beginAt < h.length ∧ (monK h q'.beginAt).attempts.size ≤ j ∧ j < (monK h (q'.beginAt + 1)).attempts.size := by
  have top : j < (monK h h.length).attempts.size := by
    rw [monK_all]; exact (Array.getElem?_eq_some_iff.mp recd).1
  have first : ∀ n, j < (monK h n).attempts.size → ∃ p, p < n ∧ (monK h p).attempts.size ≤ j ∧
      j < (monK h (p+1)).attempts.size := by
    intro n
    induction n with
    | zero => intro hz; simp [monK, cutMon, monitor] at hz
    | succ n ih =>
      intro hs
      by_cases hn : j < (monK h n).attempts.size
      · obtain ⟨p, lt, r⟩ := ih hn; exact ⟨p, by omega, r⟩
      · exact ⟨n, by omega, by omega, hs⟩
  obtain ⟨p, plt, pre, post⟩ := first _ top
  have he := List.getElem?_eq_getElem plt
  obtain ⟨att, -⟩ := monK_snoc he
  have ar := observe_rel installed (monK h p) h[p]
  have pos := monK_pos (h := h) (k := p) (by omega)
  have final := steps_mono h (show p + 1 ≤ h.length by omega)
  rw [monK_all] at final
  obtain ⟨qx, hx⟩ : ∃ qx, (monK h (p+1)).attempts[j]? = some qx := ⟨_, Array.getElem?_eq_getElem post⟩
  have beg : q'.beginAt = p := by
    have b0 : qx.beginAt = (monK h p).pos := ar.2.2.2.2 j qx pre (by rw [← att]; exact hx)
    obtain ⟨qf, hf, ⟨bf, _, _⟩, _⟩ := final.2.1 j qx hx
    rw [Option.some.inj (recd.symm.trans hf), bf, b0, pos]
  rw [beg]
  exact ⟨plt, pre, post⟩

/-- Once an attempt's finish is recorded, or when it is the last attempt, no later
attempt began before its recorded end. -/
theorem noEarlierNext_of {h : List Edge} {idx : Nat} {q : Attempt}
    (recd : (cutMon h).attempts[idx]? = some q)
    (closed : q.finishAt.isSome = true ∨ (cutMon h).attempts.size ≤ idx + 1) : NoEarlierNext h idx q := by
  intro j q' lj hq'
  rcases closed with fin | lastOne
  · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp fin
    rw [hf]
    show f ≤ q'.beginAt
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨flt, act⟩ := finish_at recd hf
    obtain ⟨_, _, post⟩ := created hq'
    have grow := (steps_mono h (show q'.beginAt + 1 ≤ f by omega)).1
    rcases act with a | small
    · have := last_all h f idx a
      omega
    · omega
  · have := (Array.getElem?_eq_some_iff.mp hq').1
    omega

end ProvableZdr.Gate.Contracts.Reply
