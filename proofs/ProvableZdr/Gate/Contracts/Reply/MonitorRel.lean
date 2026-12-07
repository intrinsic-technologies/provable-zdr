import ProvableZdr.Gate.Contracts.Reply.ObserveShape

/-! What one monitor edge does to the recorded attempts: only the active
attempt changes; its begin, a set child and a set kill never change; a new
attempt starts fresh at this edge; the active index changes only by finishing
or by a new attempt. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate LinuxUser
open ProvableZdr.Gate.Contracts.Attempt (inv_forIn inv_bind_forIn feed_def modifyAttempt_def requestStep_def fileStep_def
  modifyAttempt_session modifyAttempt_active modifyAttempt_get modifyAttempt_pos)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- An attempt record after one change: same begin; a set child or kill is kept. -/
def AttStep (q q' : Attempt) : Prop :=
  q'.beginAt = q.beginAt ∧ (q.child.isSome = true → q'.child = q.child) ∧ (q.kill.isSome = true → q'.kill = q.kill)

theorem AttStep.refl (q : Attempt) : AttStep q q := ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem AttStep.trans {q q' q''} (a : AttStep q q') (b : AttStep q' q'') : AttStep q q'' := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  refine ⟨b1.trans a1, fun h => (b2 (by rw [a2 h]; exact h)).trans (a2 h), fun h => (b3 (by rw [a3 h]; exact h)).trans (a3 h)⟩

def Rel (a x : Monitor) : Prop :=
  x.pos = a.pos ∧ a.attempts.size ≤ x.attempts.size ∧
  (∀ j q, a.attempts[j]? = some q → ∃ q', x.attempts[j]? = some q' ∧ AttStep q q' ∧
    (a.active ≠ some j → q' = q)) ∧
  (∀ j, x.active = some j → a.active = some j ∨ a.attempts.size ≤ j) ∧
  (∀ j q', a.attempts.size ≤ j → x.attempts[j]? = some q' → q'.beginAt = a.pos)

theorem Rel.refl (a : Monitor) : Rel a a :=
  ⟨rfl, Nat.le_refl _, fun j q h => ⟨q, h, AttStep.refl q, fun _ => rfl⟩, fun j h => .inl h,
    fun j q' le h => absurd (Array.getElem?_eq_some_iff.mp h).1 (by omega)⟩

theorem Rel.trans {a b x} (r : Rel a b) (s : Rel b x) : Rel a x := by
  obtain ⟨p1, z1, k1, act1, new1⟩ := r
  obtain ⟨p2, z2, k2, act2, new2⟩ := s
  refine ⟨p2.trans p1, Nat.le_trans z1 z2, ?_, ?_, ?_⟩
  · intro j q h
    obtain ⟨q1, h1, s1, f1⟩ := k1 j q h
    obtain ⟨q2, h2, s2, f2⟩ := k2 j q1 h1
    refine ⟨q2, h2, s1.trans s2, fun na => ?_⟩
    have nb : b.active ≠ some j := by
      intro bj
      rcases act1 j bj with aj | big
      · exact na aj
      · exact absurd (Array.getElem?_eq_some_iff.mp h).1 (by omega)
    rw [f2 nb, f1 na]
  · intro j xj
    rcases act2 j xj with bj | big
    · exact act1 j bj
    · exact .inr (Nat.le_trans z1 big)
  · intro j q' le h
    by_cases old : j < b.attempts.size
    · obtain ⟨q1, h1⟩ : ∃ q1, b.attempts[j]? = some q1 := ⟨_, Array.getElem?_eq_getElem old⟩
      have n1 := new1 j q1 le h1
      obtain ⟨q2, h2, ⟨s1, _, _⟩, _⟩ := k2 j q1 h1
      rw [h] at h2; cases h2
      exact s1.trans n1
    · exact (new2 j q' (by omega) h).trans p1

theorem rel_fields {a x : Monitor} (att : x.attempts = a.attempts) (act : x.active = a.active)
    (pos : x.pos = a.pos) : Rel a x := by
  refine ⟨pos, by rw [att]; exact Nat.le_refl _, fun j q h => ⟨q, by rw [att]; exact h, AttStep.refl q, fun _ => rfl⟩,
    fun j h => .inl (act ▸ h), fun j q' le h => ?_⟩
  rw [att] at h
  exact absurd (Array.getElem?_eq_some_iff.mp h).1 (by omega)

theorem rel_modify {a : Monitor} {f : Attempt → Attempt}
    (hf : ∀ j q, a.active = some j → a.attempts[j]? = some q → AttStep q (f q)) : Rel a (ModifyAttempt a f) := by
  have size : (ModifyAttempt a f).attempts.size = a.attempts.size := modifyAttempt_size a f
  refine ⟨modifyAttempt_pos a f, by rw [size]; exact Nat.le_refl _, fun j q h => ?_, fun j h => .inl (by rwa [modifyAttempt_active] at h),
    fun j q' le h => absurd (Array.getElem?_eq_some_iff.mp h).1 (by omega)⟩
  rw [modifyAttempt_get]
  split
  · rename_i act
    exact ⟨f q, by simp [h], hf j q act h, fun n => absurd act n⟩
  · exact ⟨q, h, AttStep.refl q, fun _ => rfl⟩

theorem rel_push {a : Monitor} {x : Monitor} {i : Nat} (pos : x.pos = a.pos)
    (att : x.attempts = a.attempts.push {beginAt := a.pos}) (act : x.active = some i) (hi : i = a.attempts.size) :
    Rel a x := by
  subst hi
  refine ⟨pos, by rw [att]; simp, fun j q h => ⟨q, ?_, AttStep.refl q, fun _ => rfl⟩, fun j h => ?_, fun j q' le h => ?_⟩
  · rw [att, Array.getElem?_push]
    have := (Array.getElem?_eq_some_iff.mp h).1
    rw [if_neg (by omega)]; exact h
  · rw [act] at h; cases h; exact .inr (Nat.le_refl _)
  · rw [att, Array.getElem?_push] at h
    split at h
    · cases h; rfl
    · exact absurd (Array.getElem?_eq_some_iff.mp h).1 (by simp at *; omega)

theorem rel_finish {a x b : Monitor} {f : Attempt → Attempt}
    (att : x.attempts = (ModifyAttempt b f).attempts) (hb_att : b.attempts = a.attempts)
    (hb_act : b.active = a.active) (hb_pos : b.pos = a.pos) (hf : ∀ q, AttStep q (f q))
    (pos : x.pos = a.pos) (act : x.active = none ∨ x.active = a.active) : Rel a x := by
  have r := (rel_fields (a := a) (x := b) hb_att hb_act hb_pos).trans (rel_modify (a := b) (f := f) (fun _ q _ _ => hf q))
  obtain ⟨_, z, k, _, new⟩ := r
  refine ⟨pos, by rw [att]; exact z, fun j q h => ?_, fun j h => ?_, fun j q' le h => new j q' le (att ▸ h)⟩
  · obtain ⟨q', h', st, same⟩ := k j q h
    exact ⟨q', att ▸ h', st, same⟩
  · rcases act with n | e
    · rw [n] at h; cases h
    · exact .inl (e ▸ h)

theorem rel_feed (a : Monitor) (input : Input) : Rel a (Feed a input) := by
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact rel_fields rfl rfl rfl
    | exact rel_push rfl rfl rfl rfl
    | exact rel_push (modifyAttempt_pos _ _) rfl rfl (by simp_all)
    | exact rel_push rfl rfl rfl (by simp_all)
    | exact rel_finish rfl rfl rfl rfl (fun q => ⟨rfl, fun _ => rfl, fun _ => rfl⟩) (modifyAttempt_pos _ _) (.inl rfl)
    | exact rel_finish rfl rfl rfl rfl (fun q => ⟨rfl, fun _ => rfl, fun _ => rfl⟩) (modifyAttempt_pos _ _)
        (.inr (modifyAttempt_active _ _))
    | skip
  all_goals fail "leaf"

macro "attstep_tac " hq:ident : tactic => `(tactic| (
  intro j q' act h
  have e := $hq j act
  rw [h] at e; cases e
  refine ⟨rfl, ?_, ?_⟩ <;> (intro hs; simp_all)))

theorem requestStep_rel (a : Monitor) (q : Attempt) (e : Edge) (c : Call) (n : Int)
    (hq : ∀ i, a.active = some i → a.attempts[i]? = some q) : Rel a (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact Rel.refl _
    | exact rel_fields rfl rfl rfl
    | exact rel_feed _ _
    | exact (rel_fields rfl rfl rfl).trans (rel_feed _ _)
    | exact rel_modify (by attstep_tac hq)
    | exact (rel_modify (by attstep_tac hq)).trans (rel_feed _ _)
    | exact (rel_modify (by attstep_tac hq)).trans ((rel_fields rfl rfl rfl).trans (rel_feed _ _))
    | skip
  all_goals fail "leaf"

theorem fileStep_rel (a : Monitor) (e : Edge) (c : Call) (n : Int) : Rel a (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact Rel.refl _
    | exact rel_fields rfl rfl rfl
    | exact rel_feed _ _
    | exact (rel_fields rfl rfl rfl).trans (rel_feed _ _)
    | exact (rel_fields rfl rfl rfl).trans ((rel_fields rfl rfl rfl).trans (rel_feed _ _))
    | skip
  all_goals fail "leaf"

theorem acceptBytes_rel (a : Monitor) (bs : ByteArray) : Rel a (acceptBytes a bs) := by
  unfold acceptBytes
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact Rel.refl _
    | exact rel_fields rfl rfl rfl
    | exact (rel_fields rfl rfl rfl).trans (rel_modify (fun j q _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩))
    | exact rel_modify (fun j q _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩)
    | skip
  all_goals fail "leaf"

macro "rel_leaf" : tactic => `(tactic| first
  | assumption
  | (refine Rel.trans ?_ (rel_fields rfl rfl rfl); assumption)
  | (refine Rel.trans ?_ (rel_feed _ _); assumption)
  | (refine Rel.trans ?_ ((rel_fields rfl rfl rfl).trans (rel_feed _ _)); assumption)
  | (refine Rel.trans ?_ (acceptBytes_rel _ _); assumption)
  | (refine Rel.trans ?_ (fileStep_rel _ _ _ _); assumption)
  | (refine Rel.trans ?_ (requestStep_rel _ _ _ _ _ ?_); assumption; (intro i' h'; simp_all))
  | (refine Rel.trans ?_ ((rel_feed _ _).trans ((rel_fields rfl rfl rfl).trans (rel_feed _ _))); assumption)
  | (refine Rel.trans ?_ ((rel_fields rfl rfl rfl).trans ((rel_fields rfl rfl rfl).trans (rel_feed _ _))); assumption))

/-- One monitor edge relates the attempts before and after it. -/
theorem observe_rel (m : Model) (a : Monitor) (e : Edge) : Rel a (observe m a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ (Rel.refl a) ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals rel_leaf
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.trans (rel_feed b' (.nsm raw))
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | rel_leaf
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.trans (rel_fields rfl rfl rfl))
      · exact hJ _ _ hb

end ProvableZdr.Gate.Contracts.Reply
