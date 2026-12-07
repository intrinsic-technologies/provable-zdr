import ProvableZdr.Gate.Proof.Sub.KfFields.SinkMonitor
import ProvableZdr.Gate.Contracts.Reply.MonitorFinish
import ProvableZdr.Gate.Contracts.Reply.ForkWindow
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Contracts.Attempt Contracts.Reply
open Pid1OpenSites.Launch

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- An uncollected attempt has no output and has not reached EOF. The extra predicate
remembers that its slot was also uncollected at a specified earlier prefix. -/
structure Unread (P : Nat → Prop) (a : Monitor) : Prop where
  future : ∀ j, a.attempts.size ≤ j → P j
  row : ∀ j q, a.attempts[j]? = some q → q.waited = none → P j ∧ q.output = .empty ∧ q.drained = false

variable {P : Nat → Prop}

theorem Unread.congr {a b : Monitor} (h : Unread P a) (arr : b.attempts = a.attempts) : Unread P b :=
  ⟨arr ▸ h.future,arr ▸ h.row⟩

private theorem Unread.push {a b : Monitor} {pos : Nat} (h : Unread P a)
    (arr : b.attempts = a.attempts.push {beginAt := pos}) : Unread P b := by
  constructor
  · intro j le; apply h.future j; rw [arr, Array.size_push] at le; omega
  · intro j q found
    rw [arr, Array.getElem?_push] at found
    split at found
    · rename_i same
      cases found
      exact fun _ => ⟨h.future j (by omega),rfl,rfl⟩
    · exact h.row j q found

theorem Unread.modify {a : Monitor} (h : Unread P a) (f : Attempt → Attempt)
    (ok : ∀ j x, a.active = some j → a.attempts[j]? = some x → (f x).waited = none →
      P j ∧ (f x).output = .empty ∧ (f x).drained = false) : Unread P (ModifyAttempt a f) := by
  constructor
  · simpa only [modifyAttempt_size] using h.future
  · intro j q found
    rw [modifyAttempt_get] at found
    split at found
    · rename_i active
      obtain ⟨x,old,rfl⟩ := Option.map_eq_some_iff.mp found
      exact ok j x active old
    · exact h.row j q found

private theorem Unread.sameFields {a : Monitor} (h : Unread P a) (f : Attempt → Attempt)
    (same : ∀ q, (f q).waited = q.waited ∧ (f q).output = q.output ∧ (f q).drained = q.drained) :
    Unread P (ModifyAttempt a f) := by
  apply h.modify
  intro j x _ found clear
  obtain ⟨w,o,d⟩ := same x
  rw [w] at clear
  rw [o,d]; exact h.row j x found clear

private theorem Unread.editSame {a b last : Monitor} {f : Attempt → Attempt} (h : Unread P a)
    (arr : last.attempts = (ModifyAttempt b f).attempts) (base : b.attempts = a.attempts)
    (same : ∀ q, (f q).waited = q.waited ∧ (f q).output = q.output ∧ (f q).drained = q.drained) :
    Unread P last := ((h.congr base).sameFields f same).congr arr

theorem Unread.accept {a : Monitor} (h : Unread P a) (bs : ByteArray) : Unread P (acceptBytes a bs) := by
  unfold acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h.congr rfl
    | exact h.editSame rfl rfl (fun _ => ⟨rfl,rfl,rfl⟩)

theorem Unread.feed {a : Monitor} (h : Unread P a) (input : Input) : Unread P (Feed a input) := by
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact h.push rfl
    | exact h.congr rfl
    | exact h.editSame rfl rfl (fun _ => ⟨rfl,rfl,rfl⟩)
    | (apply Unread.push _ rfl; apply h.editSame rfl rfl; exact fun _ => ⟨rfl,rfl,rfl⟩)

private theorem Unread.feed_terminal {b : Monitor} (h : Unread P b) (input : Input) :
    Unread P (Feed {b with terminalKill := true} input) := (h.congr (b := {b with terminalKill := true}) rfl).feed input

set_option maxHeartbeats 4000000 in
theorem Unread.requestStep {a : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int} {i : Nat}
    (h : Unread P a) (act : a.active = some i) (found : a.attempts[i]? = some q) :
    Unread P (RequestStep a q e c n) := by
  have keep (f : Attempt → Attempt)
      (ok : (f q).waited = none → P i ∧ (f q).output = .empty ∧ (f q).drained = false) :
      Unread P (ModifyAttempt a f) := by
    apply h.modify
    intro j x atJ atX
    obtain rfl := Option.some.inj (act.symm.trans atJ)
    obtain rfl := Option.some.inj (found.symm.trans atX)
    exact ok
  have old := h.row i q found
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals (try dsimp only [pure])
  all_goals first
    | exact h
    | exact h.congr rfl
    | exact h.feed _
    | exact keep _ old
    | exact (keep _ old).feed _
    | exact (keep _ old).feed_terminal _
    | exact keep _ (fun w => Option.noConfusion w)
    | exact keep _ (by intro w; simp_all)
    | exact (keep _ (by intro w; simp_all)).feed _
    | skip
  all_goals fail "request row"

theorem Unread.fileStep {a : Monitor} {e : Edge} {c : Call} {n : Int} (h : Unread P a) :
    Unread P (FileStep a e c n) := by
  rw [fileStep_def]
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact h
    | exact h.congr rfl
    | exact h.feed _
    | (refine Unread.feed (Unread.congr h ?_) _; rfl)
    | skip
  all_goals fail "leaf"

set_option maxHeartbeats 4000000 in
/-- One edge keeps every attempt unread until collected. -/
theorem observe_unread {model : Model} {a : Monitor} {e : Edge} (h : Unread P a) :
    Unread P (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine gen_bind_forIn (Q := Unread P) _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.congr rfl
      | exact hb.accept _
  · intro b hb
    inv_have_step
    split
    gen_jp_step (Unread P)
    · intro x b hb
      refine gen_bind_forIn (Q := Unread P) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        change Unread P (Feed b' (.nsm raw))
        exact hb'.feed _
      · intro b hb
        repeat' (first
          | gen_jp_step (Unread P)
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | exact hb
          | exact hb.congr rfl
          | exact hb.feed _
          | exact hb.fileStep
          | exact hb.requestStep ‹_› ‹_›
          | (refine Unread.feed (Unread.congr hb ?_) _; rfl)
          | (refine Unread.feed (Unread.congr (Unread.feed hb .fatal) ?_) _; rfl)
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.congr rfl)
      · exact hJ _ _ hb

theorem Unread.along {h : List Edge} (h0 : Unread P (monAt installed h)) (tail : List Edge) :
    Unread P (monAt installed (h ++ tail)) := by
  induction tail generalizing h with
  | nil => simpa using h0
  | cons e rest ih =>
    have one : Unread P (monAt installed (h ++ [e])) := by
      rw [KfFields.SinkMonitor.monAt_append]
      exact (observe_unread (model := installed) (e := e) h0).congr rfl
    simpa using ih one

theorem unreadAt (h : List Edge) : Unread (fun _ => True) (monAt installed h) := by
  have boot : Unread (fun _ => True) (monAt installed []) :=
    ⟨fun _ _ => trivial,fun _ _ found => by simp [monAt,monitor] at found⟩
  simpa using boot.along h

theorem unwaitedPrefix {h : List Edge} {k i : Nat} {q old : Attempt} (found : (monAt installed h).attempts[i]? = some q)
    (clear : q.waited = none) (before : (monK h k).attempts[i]? = some old) : old.waited = none := by
  let was (j : Nat) := ∀ x, (monK h k).attempts[j]? = some x → x.waited = none
  have start : Unread was (monK h k) := by
    constructor
    · intro j le x pos
      rw [Array.getElem?_eq_none (by omega)] at pos
      contradiction
    · intro j x pos none_
      refine ⟨?_,((unreadAt (h.take k)).row j x pos none_).2⟩
      intro y other
      cases Option.some.inj (pos.symm.trans other)
      exact none_
  have stop := start.along (h.drop k)
  rw [List.take_append_drop] at stop
  exact (stop.row i q found clear).1 old before

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
