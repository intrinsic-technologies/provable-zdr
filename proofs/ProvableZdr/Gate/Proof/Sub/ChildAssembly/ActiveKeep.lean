import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory

/-! # The monitor keeps its active attempt across every edge but a `write` of PID 1

The monitor clears `active` only in `feed` on `.sent`, when the session has sent a reply frame,
and `observe` feeds `.sent` only on the result of a `write` (1) of PID 1. So an edge that reports
no `write` of PID 1 keeps an active attempt active (`On.observe`), and so does a run of such edges
(`on_append`). -/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly.ActiveKeep
open Spec Spec.Gate LinuxUser
open Contracts.Attempt (inv_bind_forIn requestStep_def fileStep_def modifyAttempt_active)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- The edge reports no `write` of PID 1. -/
def NoWrite (e : Edge) : Prop := ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 1

/-- The monitor has an active attempt. A structure, so that the observer's join points can be
traversed against it. -/
structure On (a : Monitor) : Prop where
  some : a.active.isSome = true

theorem On.fields {a b : Monitor} (h : On a) (act : b.active = a.active) : On b := ⟨act ▸ h.some⟩

theorem On.modify {a : Monitor} (h : On a) (f : Attempt → Attempt) : On (ModifyAttempt a f) :=
  h.fields (modifyAttempt_active a f)

theorem On.feed {a : Monitor} (h : On a) (input : Input) (ns : Launch.NonSent input) :
    On (Feed a input) := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h.some
  exact ⟨by rw [(Launch.LoopStay.feed_non_sent_step a input ns).active_stays i hi]; rfl⟩

theorem On.accept {a : Monitor} (h : On a) (bs : ByteArray) : On (acceptBytes a bs) := by
  unfold acceptBytes
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact h
    | exact h.fields rfl
    | (refine On.modify ?_ _; exact h.fields rfl)
    | skip
  all_goals fail "leaf"

theorem On.request {a : Monitor} (h : On a) (q : Attempt) (e : Edge) (c : Call) (n : Int) :
    On (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact h
    | exact h.fields rfl
    | exact h.modify _
    | exact h.feed _ trivial
    | (refine On.feed ?_ _ trivial; exact h.fields rfl)
    | (refine On.feed ?_ _ trivial; exact h.modify _)
    | (refine On.feed ?_ _ trivial; exact On.fields (h.modify _) rfl)
    | skip
  all_goals fail "leaf"

theorem On.file {a : Monitor} (h : On a) (e : Edge) (c : Call) (n : Int) :
    On (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | exact h
    | exact h.fields rfl
    | exact h.feed _ trivial
    | (refine On.feed ?_ _ trivial; exact h.fields rfl)
    | skip
  all_goals fail "leaf"

/-- The `.sent` arm of `observe` is a `write` of PID 1. -/
theorem sent_absurd {e : Edge} {c : Call} (no : NoWrite e) (hc : e.call = some c)
    (tid : ¬ (c.tid != pid1) = true) (nr : (c.nr == 1) = true) : False :=
  no c hc (by simpa using tid) (beq_iff_eq.mp nr)

set_option maxHeartbeats 4000000 in
theorem On.observe {m : Model} {a : Monitor} {e : Edge} (no : NoWrite e) (h : On a) :
    On (observe m a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.fields rfl
      | exact hb.accept _
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.feed (.nsm raw) trivial
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | exact hb
          | exact hb.fields rfl
          | exact hb.feed _ trivial
          | (refine On.feed ?_ _ trivial; exact hb.fields rfl)
          | (refine On.feed ?_ _ trivial; refine On.fields (hb.feed _ trivial) rfl)
          | exact hb.request _ _ _ _
          | exact hb.file _ _ _
          | (exfalso; exact sent_absurd no ‹_› ‹_› ‹_›)
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.fields rfl)
      · exact hJ _ _ hb

theorem monAt_snoc {m : Model} (h : List Edge) (e : Edge) :
    monAt m (h ++ [e]) = {observe m (monAt m h) e with pos := (monAt m h).pos + 1} := by
  simp [monAt, monitor, List.foldl_append]

/-- A run of edges without a `write` of PID 1 keeps an active attempt active. -/
theorem on_append {m : Model} {h : List Edge} (seg : List Edge) (no : ∀ e ∈ seg, NoWrite e)
    (on : On (monAt m h)) : On (monAt m (h ++ seg)) := by
  induction seg generalizing h with
  | nil => simpa using on
  | cons e rest ih =>
    have step : On (monAt m (h ++ [e])) := by
      rw [monAt_snoc]
      exact (on.observe (no e List.mem_cons_self)).fields rfl
    simpa using ih (fun x mem => no x (List.mem_cons_of_mem _ mem)) step

end ProvableZdr.Gate.Proof.Sub.ChildAssembly.ActiveKeep
