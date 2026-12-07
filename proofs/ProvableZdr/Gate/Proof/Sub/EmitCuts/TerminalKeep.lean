import ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncGuardObserve

/-! # In a truncation phase, only PID 1's own completed calls move the monitor (TCL2)

Once the session is in `.truncating`, `.retryTruncate` or `.paused`, an edge that completes no PID-1
call (any other task's turn, a network turn, a PID-1 instruction, a PID-1 call that blocks) keeps the
session phase, `retryRemaining` and `truncateAttempted`. Proved from `Spec/Gate/Observation.lean`
with the skeleton of `MInv.observe`. Additive. -/
namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance

namespace TermKeep

/-- The three truncation phases. -/
def Term (p : Phase) : Prop := p = .truncating ∨ p = .retryTruncate ∨ p = .paused

/-- A step with neither a truncation result nor a retry wake keeps a truncation phase. -/
theorem step_phase {s : Session} {x : Input} (term : Term s.phase)
    (hx : ∀ r, x ≠ .truncateResult r) (hw : x ≠ .retryWake) : (step s x).phase = s.phase := by
  have adv : Advance s x = s := by
    rcases s with ⟨life, phase, pending, actions⟩
    simp only [Term] at term
    rw [advance_def]
    rcases term with rfl | rfl | rfl <;> cases x
    all_goals first | exact absurd rfl (hx _) | exact absurd rfl hw | rfl
  unfold step
  dsimp only
  rw [adv, drain_quiet _ _ (by rcases term with h | h | h <;> rw [h] <;> rfl)]

/-- The kept part of the monitor, for a fixed start `a`. -/
def Same (a b : Monitor) : Prop :=
  b.session.phase = a.session.phase ∧ b.retryRemaining = a.retryRemaining ∧
    b.truncateAttempted = a.truncateAttempted

theorem Same.upd {a b c : Monitor} (h : Same a b) (s : c.session.phase = b.session.phase)
    (r : c.retryRemaining = b.retryRemaining) (t : c.truncateAttempted = b.truncateAttempted) :
    Same a c :=
  ⟨s.trans h.1, r.trans h.2.1, t.trans h.2.2⟩

theorem feed_remaining (b : Monitor) (x : Input) : (Feed b x).retryRemaining = b.retryRemaining := by
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals simp_all [pure]
  all_goals (rw [modifyAttempt_def]; split <;> rfl)

theorem modifyAttempt_remaining (b : Monitor) (f : Attempt → Attempt) :
    (ModifyAttempt b f).retryRemaining = b.retryRemaining := by
  rw [modifyAttempt_def]; split <;> rfl

theorem Same.feed {a b : Monitor} {x : Input} (term : Term a.session.phase) (h : Same a b)
    (hx : ∀ r, x ≠ .truncateResult r) (hw : x ≠ .retryWake) : Same a (Feed b x) := by
  refine h.upd ?_ (feed_remaining b x) (TruncGuard.feed_att b x)
  rw [TruncGuard.feed_session]
  exact step_phase (h.1 ▸ term) hx hw

theorem Same.modify {a b : Monitor} (h : Same a b) (f : Attempt → Attempt) : Same a (ModifyAttempt b f) :=
  h.upd (by rw [modifyAttempt_session]) (modifyAttempt_remaining b f) (TruncGuard.modifyAttempt_att b f)

theorem Same.accept {a b : Monitor} (h : Same a b) (bs : ByteArray) : Same a (acceptBytes b bs) := by
  have f := TruncGuard.accept_fields b bs
  refine h.upd (by rw [f.1]) ?_ f.2
  unfold acceptBytes
  dsimp only [Id.run]
  repeat' split
  all_goals simp [pure]
  all_goals (rw [modifyAttempt_def]; split <;> rfl)

/-- `Same` together with the fixed start phase being a truncation phase. -/
def Inv (a b : Monitor) : Prop := Term a.session.phase ∧ Same a b

theorem Inv.modify {a b : Monitor} (h : Inv a b) (f : Attempt → Attempt) : Inv a (ModifyAttempt b f) :=
  ⟨h.1, h.2.modify f⟩

theorem Inv.upd {a b c : Monitor} (h : Inv a b) (s : c.session.phase = b.session.phase)
    (r : c.retryRemaining = b.retryRemaining) (t : c.truncateAttempted = b.truncateAttempted) : Inv a c :=
  ⟨h.1, h.2.upd s r t⟩

theorem Inv.feed {a b : Monitor} {x : Input} (h : Inv a b)
    (hx : ∀ r, x ≠ .truncateResult r) (hw : x ≠ .retryWake) : Inv a (Feed b x) :=
  ⟨h.1, h.2.feed h.1 hx hw⟩

theorem Inv.accept {a b : Monitor} (h : Inv a b) (bs : ByteArray) : Inv a (acceptBytes b bs) :=
  ⟨h.1, h.2.accept bs⟩

/-- No PID-1 call completes on the edge. -/
def NoPid1Result (e : Edge) : Prop := ∀ c, e.call = some c → c.tid = pid1 → c.result = none

theorem no_result {e : Edge} {c : Call} {n : Int} (no : NoPid1Result e) (hc : e.call = some c)
    (ht : ¬(c.tid != pid1) = true) (hn : c.result = some n) : False := by
  have := no c hc (by simpa using ht)
  rw [hn] at this
  cases this

set_option maxHeartbeats 4000000 in
/-- **An edge that completes no PID-1 call keeps a truncation phase, `retryRemaining` and
`truncateAttempted`.** -/
theorem observe_keep {model : Model} {a : Monitor} {e : Edge} (term : Term a.session.phase)
    (no : NoPid1Result e) : Inv a (observe model a e) := by
  have h0 : Inv a a := ⟨term, rfl, rfl, rfl⟩
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ h0 ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.upd rfl rfl rfl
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
        refine hb'.feed (x := .nsm raw) ?_ ?_
        · intro r hr; cases hr
        · intro hr; cases hr
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | (exact hb)
          | (exfalso; exact no_result no ‹e.call = some _› ‹¬(_ != pid1) = true› ‹Call.result _ = some _›)
          | (exact hb.upd rfl rfl rfl)
          | (exact hb.modify _)
          | (apply_assumption)
          | skip
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.upd rfl rfl rfl)
      · exact hJ _ _ hb

end TermKeep

end ProvableZdr.Gate.Contracts.Attempt
