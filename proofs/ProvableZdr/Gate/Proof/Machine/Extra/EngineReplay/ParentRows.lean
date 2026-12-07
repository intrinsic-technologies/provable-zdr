import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Retained
import ProvableZdr.Gate.Contracts.Reply.MonitorAct

/-!
# Attempt rows across a monitor edge

Every monitor edge except a PID-1 `pipe2` or `fork` keeps the fields a child projection reads
from an attempt row: its child, its pipes and its begin. The window of the active row may close
at the edge, and a new row has no child. The active row's window is open before and after.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser
open ProvableZdr.Gate.Contracts.Attempt (feed_def modifyAttempt_def requestStep_def fileStep_def
  modifyAttempt_active modifyAttempt_get modifyAttempt_pos inv_bind_forIn)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- The projection fields of a row are kept; its window closes at most at `pos`. -/
structure RowKeep (pos : Nat) (q q' : Attempt) : Prop where
  child : q'.child = q.child
  pipes : q'.pipes = q.pipes
  beginAt : q'.beginAt = q.beginAt
  finish : q'.finishAt = q.finishAt ∨ (q.finishAt = none ∧ q'.finishAt = some pos)

theorem RowKeep.refl (pos : Nat) (q : Attempt) : RowKeep pos q q := ⟨rfl, rfl, rfl, .inl rfl⟩

theorem RowKeep.trans {pos q q' q''} (a : RowKeep pos q q') (b : RowKeep pos q' q'') : RowKeep pos q q'' := by
  refine ⟨b.child.trans a.child, b.pipes.trans a.pipes, b.beginAt.trans a.beginAt, ?_⟩
  rcases a.finish with same | ⟨was, now⟩
  · rcases b.finish with same' | ⟨was', now'⟩
    · exact .inl (same'.trans same)
    · exact .inr ⟨same ▸ was', now'⟩
  · rcases b.finish with same' | ⟨was', now'⟩
    · exact .inr ⟨was, same'.trans now⟩
    · rw [now] at was'; cases was'

/-- The active row's window is open. -/
def ActiveOpen (a : Monitor) : Prop :=
  ∀ i q, a.active = some i → a.attempts[i]? = some q → q.finishAt = none

/-- What one monitor edge does to the rows a child projection reads, from the three fields
read: position, active index and rows. -/
def RowsOf (a : Monitor) (pos : Nat) (active : Option Nat) (attempts : Array Attempt) : Prop :=
  pos = a.pos ∧ (∀ i q, active = some i → attempts[i]? = some q → q.finishAt = none) ∧
  (∀ (j : Nat) (q : Attempt), a.attempts[j]? = some q → ∃ q', attempts[j]? = some q' ∧ RowKeep a.pos q q') ∧
  (∀ (j : Nat) (q' : Attempt), a.attempts[j]? = none → attempts[j]? = some q' → q'.child = none)

/-- `RowsOf` at a monitor: a structure update of other fields keeps it by definition. -/
abbrev Rows (a x : Monitor) : Prop := RowsOf a x.pos x.active x.attempts

theorem Rows.refl {a : Monitor} (open_ : ActiveOpen a) : Rows a a :=
  ⟨rfl, open_, fun _ q found => ⟨q, found, RowKeep.refl _ q⟩, fun _ _ none some => by rw [none] at some; cases some⟩

theorem Rows.trans {a b x : Monitor} (r : Rows a b) (s : Rows b x) : Rows a x := by
  obtain ⟨p1, _, k1, n1⟩ := r
  obtain ⟨p2, o2, k2, n2⟩ := s
  refine ⟨p2.trans p1, o2, fun j q found => ?_, fun j q' none some => ?_⟩
  · obtain ⟨q1, at1, keep1⟩ := k1 j q found
    obtain ⟨q2, at2, keep2⟩ := k2 j q1 at1
    exact ⟨q2, at2, keep1.trans (p1 ▸ keep2)⟩
  · cases mid : b.attempts[j]? with
    | none => exact n2 j q' mid some
    | some q1 =>
      obtain ⟨q2, at2, keep2⟩ := k2 j q1 mid
      rw [some] at at2
      cases at2
      exact keep2.child.trans (n1 j q1 none mid)

/-- Updates that keep the projection fields and the window. -/
def KeepsRow (f : Attempt → Attempt) : Prop :=
  ∀ q, (f q).child = q.child ∧ (f q).pipes = q.pipes ∧ (f q).beginAt = q.beginAt ∧ (f q).finishAt = q.finishAt

theorem rows_modify {a : Monitor} {f : Attempt → Attempt} (open_ : ActiveOpen a) (keep : KeepsRow f) :
    Rows a (ModifyAttempt a f) := by
  refine ⟨modifyAttempt_pos a f, fun i q now row => ?_, fun j q found => ?_, fun j q' none some => ?_⟩
  · rw [modifyAttempt_active] at now
    rw [modifyAttempt_get, if_pos now] at row
    obtain ⟨q0, was, rfl⟩ := Option.map_eq_some_iff.mp row
    exact (keep q0).2.2.2.trans (open_ i q0 now was)
  · rw [modifyAttempt_get]
    split
    · exact ⟨f q, by rw [found]; rfl, (keep q).1, (keep q).2.1, (keep q).2.2.1, .inl (keep q).2.2.2⟩
    · exact ⟨q, found, RowKeep.refl _ q⟩
  · rw [modifyAttempt_get] at some
    split at some <;> simp_all

theorem Rows.modify' {a b : Monitor} {f : Attempt → Attempt} (r : Rows a b) (keep : KeepsRow f) :
    Rows a (ModifyAttempt b f) :=
  r.trans (rows_modify r.2.1 keep)

theorem rows_push {a x : Monitor} (open_ : ActiveOpen a) (pos : x.pos = a.pos)
    (att : x.attempts = a.attempts.push {beginAt := a.pos}) (act : x.active = some a.attempts.size) :
    Rows a x := by
  refine ⟨pos, fun i q now row => ?_, fun j q found => ⟨q, ?_, RowKeep.refl _ q⟩, fun j q' none some => ?_⟩
  · rw [act] at now
    cases now
    rw [att, Array.getElem?_push] at row
    simp only [↓reduceIte, Option.some.injEq] at row
    rw [← row]
  · have lt := (Array.getElem?_eq_some_iff.mp found).1
    rw [att, Array.getElem?_push, if_neg (by omega)]
    exact found
  · rw [att, Array.getElem?_push] at some
    split at some
    · cases some; rfl
    · rw [none] at some; cases some

/-- Closing the active row at this edge. -/
theorem rows_finish {a b x : Monitor} (open_ : ActiveOpen a) (hb_att : b.attempts = a.attempts)
    (hb_act : b.active = a.active) (hb_pos : b.pos = a.pos)
    (att : x.attempts = (ModifyAttempt b fun q => {q with finishAt := some a.pos}).attempts)
    (pos : x.pos = a.pos) (act : x.active = none) : Rows a x := by
  refine ⟨pos, fun i q now _ => (by rw [act] at now; cases now), fun j q found => ?_, fun j q' none some => ?_⟩
  · rw [att, modifyAttempt_get, hb_att, hb_act]
    split
    · rename_i on
      refine ⟨{q with finishAt := some a.pos}, by rw [found]; rfl, rfl, rfl, rfl, .inr ⟨open_ j q on found, rfl⟩⟩
    · exact ⟨q, found, RowKeep.refl _ q⟩
  · rw [att, modifyAttempt_get, hb_att] at some
    split at some <;> simp_all

theorem rows_feed {a : Monitor} (open_ : ActiveOpen a) (input : Input) : Rows a (Feed a input) := by
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact Rows.refl open_
    | (refine rows_push open_ ?_ rfl ?_ <;> first | rfl | exact modifyAttempt_pos _ _ | simp_all)
    | (refine rows_finish open_ ?_ ?_ ?_ rfl ?_ rfl <;> first | rfl | exact modifyAttempt_pos _ _)
    | skip
  all_goals fail "leaf"

theorem Rows.feed' {a b : Monitor} (r : Rows a b) (input : Input) : Rows a (Feed b input) :=
  r.trans (rows_feed r.2.1 input)

/-- Close `Rows a x` for `x` built from `a` (or an assumed `Rows a b`) by structure updates,
`feed` and row updates that keep the projection fields. -/
macro "rows_go" : tactic => `(tactic| repeat' (first
  | assumption
  | exact Rows.refl ‹ActiveOpen _›
  | apply Rows.feed'
  | (apply Rows.modify' <;> try exact fun _ => ⟨rfl, rfl, rfl, rfl⟩)))

theorem rows_accept {a : Monitor} (open_ : ActiveOpen a) (bs : ByteArray) : Rows a (acceptBytes a bs) := by
  unfold acceptBytes
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals rows_go
  all_goals fail "leaf"

theorem rows_file {a : Monitor} (open_ : ActiveOpen a) (e : Edge) (c : Call) (n : Int) :
    Rows a (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals rows_go
  all_goals fail "leaf"

theorem rows_request {a : Monitor} (open_ : ActiveOpen a) (q : Attempt) (e : Edge) (c : Call) (n : Int)
    (pipe2 : c.nr ≠ 293) (fork : c.nr ≠ 57) : Rows a (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | (exfalso; simp_all; done)
    | rows_go
  all_goals fail "leaf"

theorem Rows.accept' {a b : Monitor} (r : Rows a b) (bs : ByteArray) : Rows a (acceptBytes b bs) :=
  r.trans (rows_accept r.2.1 bs)

theorem Rows.file' {a b : Monitor} (r : Rows a b) (e : Edge) (c : Call) (n : Int) : Rows a (FileStep b e c n) :=
  r.trans (rows_file r.2.1 e c n)

theorem Rows.request' {a b : Monitor} (r : Rows a b) (q : Attempt) (e : Edge) (c : Call) (n : Int)
    (pipe2 : c.nr ≠ 293) (fork : c.nr ≠ 57) : Rows a (RequestStep b q e c n) :=
  r.trans (rows_request r.2.1 q e c n pipe2 fork)

theorem tid_of_not_bne {t : Tid} (h : ¬(t != pid1) = true) : t = pid1 := by simpa using h

set_option hygiene false in
macro "rows_leaf" : tactic => `(tactic| repeat' (first
  | assumption
  | (apply_assumption; done)
  | apply Rows.feed'
  | apply Rows.accept'
  | apply Rows.file'
  | exact request (by assumption) (by assumption) (by assumption)
      (by assumption) (tid_of_not_bne (by assumption)) (by assumption)))

set_option maxHeartbeats 4000000 in
/-- Every part of observation preserves the projection fields if the actual request
update does so. The update receives the active row and the observed return value. -/
theorem observeRowsOfRequest (a : Monitor) (e : Edge) (open_ : ActiveOpen a)
    (request : ∀ {b i q c n}, Rows a b → b.active = some i → b.attempts[i]? = some q →
      e.call = some c → c.tid = pid1 → c.result = some n → Rows a (RequestStep b q e c n)) :
    Rows a (observe installed a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ (Rows.refl open_) ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals rows_leaf
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.feed' (.nsm raw)
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | rows_leaf
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ hb
      · exact hJ _ _ hb

/-- One monitor edge that is not a PID-1 pipe2 or fork keeps the projection fields. -/
theorem observe_rows (a : Monitor) (e : Edge) (open_ : ActiveOpen a)
    (calls : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 293 ∧ c.nr ≠ 57) :
    Rows a (observe installed a e) :=
  observeRowsOfRequest a e open_ fun rows _ _ seen parent _ =>
    rows.request' _ _ _ _ (calls _ seen parent).1 (calls _ seen parent).2

end ProvableZdr.Gate.Proof.Extra.EngineReplay
