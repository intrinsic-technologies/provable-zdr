import ProvableZdr.Gate.Contracts.Reply.MonitorRel

/-! How the active attempt changes at one monitor edge: an attempt active before the
edge, or created at it, is still active after it, or it stopped at this edge. It stops
either by recording its finish here or because a later attempt began here. (A later
attempt can begin in the same `feed` that finishes this one. That push starts again
from the attempt array as it was before the finish, so in that case the finish is not
recorded.) -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate LinuxUser
open ProvableZdr.Gate.Contracts.Attempt (inv_forIn inv_bind_forIn feed_def modifyAttempt_def requestStep_def fileStep_def
  modifyAttempt_session modifyAttempt_active modifyAttempt_get modifyAttempt_pos)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- Attempt `j` is still active in `x`, or it stopped at edge `p`. -/
def Kept (x : Monitor) (j p : Nat) : Prop :=
  x.active = some j ∨ (x.active ≠ some j ∧
    ((∃ q, x.attempts[j]? = some q ∧ q.finishAt = some p) ∨
     ∃ j' q', j < j' ∧ x.attempts[j']? = some q' ∧ q'.beginAt = p))

def Act (a x : Monitor) : Prop :=
  (∀ j, a.active = some j → j < a.attempts.size → Kept x j a.pos) ∧
  (∀ j, a.attempts.size ≤ j → j < x.attempts.size → Kept x j a.pos)

def ARel (a x : Monitor) : Prop := Rel a x ∧ Act a x

theorem kept_trans {b x : Monitor} {j p} (s : Rel b x) (v : Act b x) (hp : b.pos = p) (k : Kept b j p)
    (hj : j < b.attempts.size) : Kept x j p := by
  obtain ⟨_, _, keep, act, _⟩ := s
  rcases k with k | ⟨n, k⟩
  · rw [← hp]; exact v.1 j k hj
  · have nx : x.active ≠ some j := by
      intro xj
      rcases act j xj with bj | big
      · exact n bj
      · omega
    refine .inr ⟨nx, ?_⟩
    rcases k with ⟨q, hq, fin⟩ | ⟨j', q', lt, hq', beg⟩
    · obtain ⟨q2, h2, _, same⟩ := keep j q hq
      exact .inl ⟨q2, h2, by rw [same n]; exact fin⟩
    · obtain ⟨q2, h2, ⟨b2, _, _⟩, _⟩ := keep j' q' hq'
      exact .inr ⟨j', q2, lt, h2, b2.trans beg⟩

theorem ARel.trans {a b x : Monitor} (r : ARel a b) (s : ARel b x) : ARel a x := by
  refine ⟨r.1.trans s.1, fun j act hj => ?_, fun j le lt => ?_⟩
  · exact kept_trans s.1 s.2 r.1.1 (r.2.1 j act hj) (Nat.lt_of_lt_of_le hj r.1.2.1)
  · by_cases hb : j < b.attempts.size
    · exact kept_trans s.1 s.2 r.1.1 (r.2.2 j le hb) hb
    · rw [← r.1.1]; exact s.2.2 j (Nat.le_of_not_lt hb) lt

theorem ARel.refl (a : Monitor) : ARel a a :=
  ⟨Rel.refl a, fun j h _ => .inl h, fun j le lt => absurd lt (by omega)⟩

theorem arel_fields {a x : Monitor} (att : x.attempts = a.attempts) (act : x.active = a.active)
    (pos : x.pos = a.pos) : ARel a x :=
  ⟨rel_fields att act pos, fun j h _ => .inl (act ▸ h), fun j le lt => by rw [att] at lt; omega⟩

theorem arel_modify {a : Monitor} {f : Attempt → Attempt}
    (hf : ∀ j q, a.active = some j → a.attempts[j]? = some q → AttStep q (f q)) : ARel a (ModifyAttempt a f) :=
  ⟨rel_modify hf, fun j h _ => .inl (by rw [modifyAttempt_active]; exact h),
    fun j le lt => by rw [modifyAttempt_size] at lt; omega⟩

theorem arel_push {a : Monitor} {x : Monitor} {i : Nat} (pos : x.pos = a.pos)
    (att : x.attempts = a.attempts.push {beginAt := a.pos}) (act : x.active = some i) (hi : i = a.attempts.size) :
    ARel a x := by
  refine ⟨rel_push pos att act hi, fun j _ hj => ?_, fun j le lt => ?_⟩
  · refine .inr ⟨(by rw [act, hi]; intro e; cases e; omega), .inr ⟨a.attempts.size, {beginAt := a.pos}, hj, ?_, rfl⟩⟩
    rw [att, Array.getElem?_push]; simp
  · rw [att] at lt; simp at lt
    exact .inl (by rw [act, hi]; congr; omega)

theorem arel_finish {a x b : Monitor} {f : Attempt → Attempt}
    (att : x.attempts = (ModifyAttempt b f).attempts) (hb_att : b.attempts = a.attempts)
    (hb_act : b.active = a.active) (hb_pos : b.pos = a.pos) (hf : ∀ q, AttStep q (f q))
    (hfin : ∀ q, (f q).finishAt = some a.pos)
    (pos : x.pos = a.pos) (act : x.active = none ∨ x.active = a.active) : ARel a x := by
  refine ⟨rel_finish att hb_att hb_act hb_pos hf pos act, fun j aj hj => ?_, fun j le lt => ?_⟩
  · rcases act with n | e
    · refine .inr ⟨(by rw [n]; intro c; cases c), .inl ⟨f a.attempts[j], ?_, hfin _⟩⟩
      rw [att, modifyAttempt_get, hb_act, if_pos aj, hb_att]; simp [hj]
    · exact .inl (e ▸ aj)
  · rw [att, modifyAttempt_size, hb_att] at lt; omega

theorem arel_feed (a : Monitor) (input : Input) : ARel a (Feed a input) := by
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact arel_fields rfl rfl rfl
    | exact arel_push rfl rfl rfl rfl
    | exact arel_push (modifyAttempt_pos _ _) rfl rfl (by simp_all)
    | exact arel_push rfl rfl rfl (by simp_all)
    | exact arel_finish rfl rfl rfl rfl (fun q => ⟨rfl, fun _ => rfl, fun _ => rfl⟩) (fun q => rfl)
        (modifyAttempt_pos _ _) (.inl rfl)
    | exact arel_finish rfl rfl rfl rfl (fun q => ⟨rfl, fun _ => rfl, fun _ => rfl⟩) (fun q => rfl)
        (modifyAttempt_pos _ _) (.inr (modifyAttempt_active _ _))
    | skip
  all_goals fail "leaf"

theorem requestStep_arel (a : Monitor) (q : Attempt) (e : Edge) (c : Call) (n : Int)
    (hq : ∀ i, a.active = some i → a.attempts[i]? = some q) : ARel a (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact ARel.refl _
    | exact arel_fields rfl rfl rfl
    | exact arel_feed _ _
    | exact (arel_fields rfl rfl rfl).trans (arel_feed _ _)
    | exact arel_modify (by attstep_tac hq)
    | exact (arel_modify (by attstep_tac hq)).trans (arel_feed _ _)
    | exact (arel_modify (by attstep_tac hq)).trans ((arel_fields rfl rfl rfl).trans (arel_feed _ _))
    | skip
  all_goals fail "leaf"

theorem fileStep_arel (a : Monitor) (e : Edge) (c : Call) (n : Int) : ARel a (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact ARel.refl _
    | exact arel_fields rfl rfl rfl
    | exact arel_feed _ _
    | exact (arel_fields rfl rfl rfl).trans (arel_feed _ _)
    | exact (arel_fields rfl rfl rfl).trans ((arel_fields rfl rfl rfl).trans (arel_feed _ _))
    | skip
  all_goals fail "leaf"

theorem acceptBytes_arel (a : Monitor) (bs : ByteArray) : ARel a (acceptBytes a bs) := by
  unfold acceptBytes
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact ARel.refl _
    | exact arel_fields rfl rfl rfl
    | exact (arel_fields rfl rfl rfl).trans (arel_modify (fun j q _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩))
    | exact arel_modify (fun j q _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩)
    | skip
  all_goals fail "leaf"

macro "arel_leaf" : tactic => `(tactic| first
  | assumption
  | (refine ARel.trans ?_ (arel_fields rfl rfl rfl); assumption)
  | (refine ARel.trans ?_ (arel_feed _ _); assumption)
  | (refine ARel.trans ?_ ((arel_fields rfl rfl rfl).trans (arel_feed _ _)); assumption)
  | (refine ARel.trans ?_ (acceptBytes_arel _ _); assumption)
  | (refine ARel.trans ?_ (fileStep_arel _ _ _ _); assumption)
  | (refine ARel.trans ?_ (requestStep_arel _ _ _ _ _ ?_); assumption; (intro i' h'; simp_all))
  | (refine ARel.trans ?_ ((arel_feed _ _).trans ((arel_fields rfl rfl rfl).trans (arel_feed _ _))); assumption)
  | (refine ARel.trans ?_ ((arel_fields rfl rfl rfl).trans ((arel_fields rfl rfl rfl).trans (arel_feed _ _))); assumption))

/-- One monitor edge relates the attempts and the active index before and after it. -/
theorem observe_arel (m : Model) (a : Monitor) (e : Edge) : ARel a (observe m a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ (ARel.refl a) ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals arel_leaf
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.trans (arel_feed b' (.nsm raw))
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | arel_leaf
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.trans (arel_fields rfl rfl rfl))
      · exact hJ _ _ hb

end ProvableZdr.Gate.Contracts.Reply

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate LinuxUser
open ProvableZdr.Gate.Contracts.Attempt (inv_forIn inv_bind_forIn feed_def modifyAttempt_def requestStep_def fileStep_def
  modifyAttempt_session modifyAttempt_active modifyAttempt_get modifyAttempt_pos)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep

/-- Children and kills are kept; an attempt created since has neither. -/
def Keeps (a x : Monitor) : Prop :=
  a.attempts.size ≤ x.attempts.size ∧
  ∀ j q', x.attempts[j]? = some q' → (∃ q, a.attempts[j]? = some q ∧ q'.child = q.child ∧ q'.kill = q.kill) ∨
    (a.attempts.size ≤ j ∧ q'.child = none ∧ q'.kill = none)

theorem Keeps.trans {a b x : Monitor} (u : Keeps a b) (v : Keeps b x) : Keeps a x := by
  refine ⟨Nat.le_trans u.1 v.1, fun j q'' h => ?_⟩
  rcases v.2 j q'' h with ⟨q', hb, c1, k1⟩ | ⟨le, cn, kn⟩
  · rcases u.2 j q' hb with ⟨q, ha, c2, k2⟩ | ⟨le, cn, kn⟩
    · exact .inl ⟨q, ha, c1.trans c2, k1.trans k2⟩
    · exact .inr ⟨le, c1.trans cn, k1.trans kn⟩
  · exact .inr ⟨Nat.le_trans u.1 le, cn, kn⟩

theorem keeps_fields {a x : Monitor} (att : x.attempts = a.attempts) : Keeps a x :=
  ⟨by rw [att]; exact Nat.le_refl _, fun j q' h => .inl ⟨q', by rw [← att]; exact h, rfl, rfl⟩⟩

theorem keeps_mod {a b x : Monitor} {f : Attempt → Attempt} (att : x.attempts = (ModifyAttempt b f).attempts)
    (hb : b.attempts = a.attempts) (hf : ∀ q, (f q).child = q.child ∧ (f q).kill = q.kill) : Keeps a x := by
  refine ⟨by rw [att, modifyAttempt_size, hb]; exact Nat.le_refl _, fun j q' h => ?_⟩
  rw [att, modifyAttempt_get, hb] at h
  split at h
  · cases hq : a.attempts[j]? with
    | none => rw [hq] at h; cases h
    | some q => rw [hq] at h; cases h; exact .inl ⟨q, rfl, (hf q).1, (hf q).2⟩
  · exact .inl ⟨q', h, rfl, rfl⟩

theorem keeps_push {a x : Monitor} {p : Nat} (att : x.attempts = a.attempts.push {beginAt := p}) : Keeps a x := by
  refine ⟨by rw [att]; simp, fun j q' h => ?_⟩
  rw [att, Array.getElem?_push] at h
  split at h
  · cases h; exact .inr ⟨by omega, rfl, rfl⟩
  · exact .inl ⟨q', h, rfl, rfl⟩

theorem keeps_feed (a : Monitor) (input : Input) : Keeps a (Feed a input) := by
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact keeps_fields rfl
    | exact keeps_push rfl
    | exact keeps_mod rfl rfl (fun q => ⟨rfl, rfl⟩)
    | skip
  all_goals fail "leaf"

theorem keeps_accept (a : Monitor) (bs : ByteArray) : Keeps a (acceptBytes a bs) := by
  unfold acceptBytes
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact keeps_fields rfl
    | exact keeps_mod rfl rfl (fun q => ⟨rfl, rfl⟩)
    | skip
  all_goals fail "leaf"

/-- The monitor part way through an edge, before its call is examined. -/
def Mid (m : Model) (e : Edge) (a b : Monitor) : Prop :=
  Rel a b ∧ Keeps a b ∧ ∃ ins : List Input, b.session = ins.foldl step a.session ∧
    b.attempts.size ≤ a.attempts.size + ins.length ∧ ∀ i ∈ ins, ∃ raw, raw ∈ (m.nsm.observe e).2 ∧ i = .nsm raw

variable {m : Model} {e : Edge}

theorem Mid.fields {a b x : Monitor} (hb : Mid m e a b) (att : x.attempts = b.attempts) (act : x.active = b.active)
    (pos : x.pos = b.pos) (ses : x.session = b.session) : Mid m e a x := by
  obtain ⟨ins, h, z, from_⟩ := hb.2.2
  exact ⟨hb.1.trans (rel_fields att act pos), hb.2.1.trans (keeps_fields att), ins, ses.trans h,
    by rw [att]; exact z, from_⟩

theorem Mid.accept {a b : Monitor} (hb : Mid m e a b) (bs : ByteArray) : Mid m e a (acceptBytes b bs) := by
  obtain ⟨ins, h, z, from_⟩ := hb.2.2
  exact ⟨hb.1.trans (acceptBytes_rel b bs), hb.2.1.trans (keeps_accept b bs), ins, (acceptBytes_keep b bs).1.trans h,
    by rw [(acceptBytes_keep b bs).2]; exact z, from_⟩

theorem Mid.feed {a b : Monitor} (hb : Mid m e a b) (raw : ByteArray) (mem : raw ∈ (m.nsm.observe e).2) :
    Mid m e a (Feed b (.nsm raw)) := by
  obtain ⟨ins, h, z, from_⟩ := hb.2.2
  refine ⟨hb.1.trans (rel_feed b _), hb.2.1.trans (keeps_feed b _), ins ++ [.nsm raw], ?_, ?_, ?_⟩
  · rw [(feed_eff b _).1, h, List.foldl_append]; rfl
  · rcases (feed_eff b (.nsm raw)).2 with p | ⟨p, _⟩ <;> (rw [p]; simp; omega)
  · intro i mem'
    rcases List.mem_append.mp mem' with old | new
    · exact from_ i old
    · rw [List.mem_singleton.mp new]; exact ⟨raw, mem, rfl⟩

theorem Mid.refl (a : Monitor) : Mid m e a a :=
  ⟨Rel.refl a, keeps_fields rfl, ⟨[], rfl, by simp, fun _ m => nomatch m⟩⟩

/-- With no NSM reply on the edge, nothing was fed before the call. -/
theorem Mid.quiet {a b : Monitor} (hb : Mid m e a b) (none_ : (m.nsm.observe e).2 = []) :
    b.attempts.size = a.attempts.size ∧ b.session = a.session := by
  obtain ⟨ins, h, z, from_⟩ := hb.2.2
  have nil : ins = [] := by
    cases ins with
    | nil => rfl
    | cons i rest => obtain ⟨raw, mem, _⟩ := from_ i List.mem_cons_self; rw [none_] at mem; cases mem
  subst nil
  exact ⟨Nat.le_antisymm (by simpa using z) hb.1.2.1, h⟩

/-- The kill check of `observe`. -/
abbrev KillOk (e : Edge) (c : Call) : Attempt → Bool := fun q => q.kill.isNone && q.waited.isNone && !q.waitFailed &&
      (q.killSleep || q.cleanupNeeded) && c.args.arg2 == 9 && q.child.any (fun t =>
        c.args.arg1 == BitVec.ofNat 64 t.val &&
        (e.before.external.process? t.toProcessId).any (fun p => p.parentThread == some pid1))

theorem killOk_facts {e c q} (h : KillOk e c q = true) : q.kill = none ∧ q.child.isSome = true := by
  simp only [KillOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨k, _⟩, _⟩, _⟩, _⟩, ch⟩ := h
  refine ⟨Option.isNone_iff_eq_none.mp k, ?_⟩
  cases hc : q.child with
  | none => rw [hc] at ch; cases ch
  | some _ => rfl

/-- What a PID-1 fork, wait4 or kill edge does: the attempt active when the call is
examined, its kill check, and the request step that follows. -/
def CallGoal (m : Model) (a : Monitor) (e : Edge) (c : Call) (x : Monitor) : Prop :=
  x.valid = false ∨ ∃ b i q, Mid m e a b ∧ b.active = some i ∧ b.attempts[i]? = some q ∧
    (c.nr = 62 → q.kill = none ∧ q.child.isSome = true) ∧
    ((c.result = none ∧ x = b) ∨ ∃ n, c.result = some n ∧ x = RequestStep b q e c n)

theorem guard_of {b : Monitor} {e c i q} (act : b.active = some i) (hq : b.attempts[i]? = some q)
    (h2 : ¬ ((c.nr == 62 && !(b.active.bind (b.attempts[·]?)).any (KillOk e c)) = true)) :
    c.nr = 62 → q.kill = none ∧ q.child.isSome = true := by
  intro n
  rw [n, act] at h2
  simp only [Option.bind_some, hq, Option.any_some] at h2
  apply killOk_facts
  cases hk : KillOk e c q
  · rw [hk] at h2; simp at h2
  · rfl

theorem leaf_req {a b : Monitor} {c c' : Call} {i : Nat} {q : Attempt} {n : Int}
    (hb : Mid m e a b) (hc : e.call = some c) (hc' : e.call = some c') (act : b.active = some i)
    (hq : b.attempts[i]? = some q)
    (h2 : ¬ ((c'.nr == 62 && !(b.active.bind (b.attempts[·]?)).any (KillOk e c')) = true))
    (hr : c'.result = some n) : CallGoal m a e c (RequestStep b q e c' n) := by
  obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
  exact .inr ⟨b, i, q, hb, act, hq, guard_of act hq h2, .inr ⟨n, hr, rfl⟩⟩

theorem leaf_none {a b : Monitor} {c c' : Call}
    (hb : Mid m e a b) (hc : e.call = some c) (hc' : e.call = some c')
    (hnr : (c.nr == 57 || c.nr == 293 || c.nr == 61 || c.nr == 62) = true)
    (h1 : ¬ (((c'.nr == 57 || c'.nr == 293 || c'.nr == 61 || c'.nr == 62) &&
      (b.active.bind (b.attempts[·]?)).isNone) = true))
    (h2 : ¬ ((c'.nr == 62 && !(b.active.bind (b.attempts[·]?)).any (KillOk e c')) = true))
    (hr : ∀ n, c'.result = some n → False) : CallGoal m a e c b := by
  have same : c' = c := Option.some.inj (hc'.symm.trans hc)
  rw [same] at h1 h2 hr
  rw [hnr, Bool.true_and] at h1
  cases act : b.active with
  | none => rw [act] at h1; simp at h1
  | some i =>
    cases hq : b.attempts[i]? with
    | none => rw [act] at h1; simp [hq] at h1
    | some q =>
      refine .inr ⟨b, i, q, hb, act, hq, guard_of act hq h2, .inl ⟨?_, rfl⟩⟩
      cases h : c.result with
      | none => rfl
      | some n => exact (hr n h).elim

theorem leaf_none' {a b : Monitor} {c c' : Call}
    (hb : Mid m e a b) (hc : e.call = some c) (hc' : e.call = some c')
    (hnr : (c.nr == 57 || c.nr == 293 || c.nr == 61 || c.nr == 62) = true)
    (h1 : ¬ (((c'.nr == 57 || c'.nr == 293 || c'.nr == 61 || c'.nr == 62) &&
      (b.active.bind (b.attempts[·]?)).isNone) = true))
    (h2 : ¬ ((c'.nr == 62 && !(b.active.bind (b.attempts[·]?)).any (KillOk e c')) = true))
    (hr : c'.result = none) : CallGoal m a e c b :=
  leaf_none hb hc hc' hnr h1 h2 (fun n h => by rw [hr] at h; cases h)

open Lean Meta Elab Tactic in
/-- On `P (have J := v; body J)` with a join point taking no monitor: when `v` reaches only
`fileStep`, its calls happen with no active attempt, so `J` may assume condition `c`. -/
elab "gen_jpc_step " c:term : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let .app pred arg := tgt | throwError "gen_jpc_step: expected a monitor predicate"
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "gen_jpc_step: not a have"
  let vty ← whnfR (← inferType v)
  match vty with
  | .forallE _ _ (.forallE _ _ _ _) _ => throwError "gen_jpc_step: a monitor join point"
  | .forallE _ _ _ _ => pure ()
  | _ => throwError "gen_jpc_step: not a join point"
  let v' ← instantiateMVars v
  let has (s : String) := (v'.find? fun x => match x.constName? with
    | some n => n.toString.endsWith s
    | none => false).isSome
  let cond ← if has "fileStep" && !has "requestStep" then Term.elabTerm c (some (.sort .zero))
    else pure (mkConst ``True)
  let e ← mkAppOptM ``gen_have_jp0 #[some pred, some cond, some v, some body]
  replaceMainGoal (← g.apply e)

theorem observe_call_gen (m : Model) (a : Monitor) (e : Edge) {c : Call} (hc : e.call = some c) (who : c.tid = pid1)
    (hnr : (c.nr == 57 || c.nr == 293 || c.nr == 61 || c.nr == 62) = true) : CallGoal m a e c (observe m a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine gen_bind_forIn (Q := Mid m e a) _ _ _ _ (Mid.refl a) ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.fields rfl rfl rfl rfl
      | exact hb.accept _
  · intro b hb
    inv_have_step
    split
    gen_jp_step (Mid m e a)
    · intro r b hb
      refine gen_bind_forIn_mem (Q := Mid m e a) _ _ _ _ hb ?_ ?_
      · intro raw mem b' hb'
        exact hb'.feed raw (by rw [‹m.nsm.observe e = _›]; exact mem)
      · intro b hb
        repeat' (first
          | gen_jp_step (fun x => x = b)
          | gen_jpc_step ((b.active.bind (b.attempts[·]?)).isNone = true)
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro _ b' hb'; subst b')
          | (intro)
          | (split))
        all_goals first
          | exact .inl rfl
          | (apply leaf_req hb hc <;> assumption)
          | (apply leaf_none hb hc <;> assumption)
          | (apply leaf_none' hb hc <;> assumption)
          | (apply_assumption <;> rfl)
          | exact (‹∀ r : PUnit, True → CallGoal m a e c _› _ trivial)
          | (refine (‹∀ r : PUnit, (b.active.bind (b.attempts[·]?)).isNone = true → CallGoal m a e c _› _ ?_); simp_all; done)
          | (exfalso; simp_all; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.fields rfl rfl rfl rfl)
      · exact hJ _ _ hb

end ProvableZdr.Gate.Contracts.Reply
