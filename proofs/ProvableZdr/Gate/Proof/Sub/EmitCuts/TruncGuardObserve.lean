import ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncGuardSession
import ProvableZdr.Gate.Contracts.Attempt.Observe

namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

namespace TruncGuard

/-- The edge completes a PID-1 truncating `open` (flags `0x80201`). -/
def TruncEdge (e : Edge) : Prop :=
  ∃ c n, e.call = some c ∧ c.tid = pid1 ∧ c.result = some n ∧ c.nr = 2 ∧ c.args.arg2 = 0x80201

theorem trunc_edge_of {e : Edge} {c : Call} {n : Int} (hc : e.call = some c) (ht : ¬(c.tid != pid1) = true)
    (hn : c.result = some n) (hb : (c.nr == 2 && c.args.arg2 == 0x80201) = true) : TruncEdge e := by
  refine ⟨c, n, hc, ?_, hn, ?_, ?_⟩
  · simpa using ht
  · simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact hb.1
  · simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact hb.2

/-- The guard. -/
def MG (a : Monitor) : Prop :=
  SNext a.session ∧ (RP a.session.phase = true → a.truncateAttempted = true)

theorem modifyAttempt_att (b : Monitor) (f : Attempt → Attempt) :
    (ModifyAttempt b f).truncateAttempted = b.truncateAttempted := by
  rw [modifyAttempt_def]; split <;> rfl

theorem feed_att (b : Monitor) (x : Input) : (Feed b x).truncateAttempted = b.truncateAttempted := by
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals simp_all [modifyAttempt_att, pure]

theorem feed_session (b : Monitor) (x : Input) : (Feed b x).session = step b.session x := by
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals simp_all [modifyAttempt_session, pure]

theorem accept_fields (b : Monitor) (bs : ByteArray) :
    (acceptBytes b bs).session = b.session ∧ (acceptBytes b bs).truncateAttempted = b.truncateAttempted := by
  unfold acceptBytes
  dsimp only [Id.run]
  repeat' split
  all_goals simp [modifyAttempt_session, modifyAttempt_att, pure]

theorem snext_feed {b : Monitor} (sn : SNext b.session) (x : Input) : SNext (Feed b x).session := by
  rw [feed_session]; exact (step_guard _ x sn).2

theorem MG.feedAtt' {b : Monitor} {x : Input} (sn : SNext b.session) (att : b.truncateAttempted = true) :
    MG (Feed b x) :=
  ⟨snext_feed sn x, fun _ => by rw [feed_att]; exact att⟩

/-- `MG` together with "`truncateAttempted` is `a`'s, or the edge is a truncating open". -/
def Inv (a : Monitor) (e : Edge) (b : Monitor) : Prop :=
  MG b ∧ (b.truncateAttempted = a.truncateAttempted ∨ (TruncEdge e ∧ b.truncateAttempted = true))

theorem Inv.upd {a : Monitor} {e : Edge} {b c : Monitor} (h : Inv a e b) (s : c.session = b.session)
    (t : c.truncateAttempted = b.truncateAttempted) : Inv a e c := by
  obtain ⟨⟨sn, rp⟩, att⟩ := h
  refine ⟨⟨s ▸ sn, fun r => ?_⟩, ?_⟩
  · rw [t]; exact rp (s ▸ r)
  · rw [t]; exact att

theorem Inv.feed {a : Monitor} {e : Edge} {b : Monitor} {x : Input} (h : Inv a e b)
    (hx : ∀ r, x ≠ .truncateResult r) : Inv a e (Feed b x) := by
  obtain ⟨⟨sn, rp⟩, att⟩ := h
  have g := step_guard b.session x sn
  refine ⟨⟨by rw [feed_session]; exact g.2, fun r => ?_⟩, by rw [feed_att]; exact att⟩
  rw [feed_att]
  rw [feed_session] at r
  cases hb : RP b.session.phase with
  | true => exact rp hb
  | false => rw [g.1 hx hb] at r; cases r

theorem Inv.modify {a : Monitor} {e : Edge} {b : Monitor} (h : Inv a e b) (f : Attempt → Attempt) :
    Inv a e (ModifyAttempt b f) :=
  h.upd (modifyAttempt_session _ _) (modifyAttempt_att _ _)

theorem Inv.accept {a : Monitor} {e : Edge} {b : Monitor} (h : Inv a e b) (bs : ByteArray) :
    Inv a e (acceptBytes b bs) :=
  h.upd (accept_fields _ _).1 (accept_fields _ _).2

syntax "tg_close" : tactic
macro_rules
  | `(tactic| tg_close) => `(tactic| first
      | assumption
      | exact Inv.modify (by tg_close) _
      | (refine Inv.upd (b := ?_) (by tg_close) rfl rfl)
      | (refine Inv.feed (by tg_close) ?_
         intro r hr
         first | cases hr | (split at hr <;> cases hr) | (exfalso; simp_all)))

set_option maxHeartbeats 4000000 in
theorem Inv.requestStep {a : Monitor} {e : Edge} {b : Monitor} (h : Inv a e b) (q : Attempt) (e' : Edge)
    (c : Call) (n : Int) : Inv a e (RequestStep b q e' c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = deadlines
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | tg_close
    | skip
  all_goals fail "requestStep branch"

theorem Inv.fileStep {a : Monitor} {e : Edge} {b : Monitor} (h : Inv a e b) (e' : Edge) (c : Call) (n : Int) :
    Inv a e (FileStep b e' c n) := by
  rw [fileStep_def]
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | tg_close
    | skip
  all_goals fail "fileStep branch"

set_option maxHeartbeats 4000000 in
/-- **One monitor step keeps the guard**, and changes `truncateAttempted` only on a truncating open. -/
theorem Inv.observe {model : Model} {a : Monitor} {e : Edge} (h : MG a) : Inv a e (observe model a e) := by
  have h0 : Inv a e a := ⟨h, Or.inl rfl⟩
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ h0 ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.upd rfl rfl
      | exact hb.accept _
      | skip
    all_goals fail "event branch"
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        refine hb'.feed (x := .nsm raw) ?_
        intro r hr
        cases hr
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | (exact hb)
          | tg_close
          | (exact hb.fileStep _ _ _)
          | (exact hb.requestStep _ _ _ _)
          | (exact ⟨MG.feedAtt' hb.1.1 rfl,
              Or.inr ⟨trunc_edge_of ‹_› ‹_› ‹_› ‹_›, by rw [feed_att]⟩⟩)
          | (exact ⟨MG.feedAtt' (snext_feed hb.1.1 _) rfl,
              Or.inr ⟨trunc_edge_of ‹_› ‹_› ‹_› ‹_›, by rw [feed_att]⟩⟩)
          | (apply_assumption)
          | skip
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.upd rfl rfl)
      · exact hJ _ _ hb

theorem mg_empty : MG ({} : Monitor) := ⟨snext_empty, fun r => by simp [RP] at r⟩

end TruncGuard

end ProvableZdr.Gate.Contracts.Attempt
