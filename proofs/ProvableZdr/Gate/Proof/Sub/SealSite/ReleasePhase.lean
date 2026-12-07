import ProvableZdr.Gate.Proof.Sub.SealSite.ActiveAttempt

/-! The session phase across the release window (piece 4).

Monitor level. The session changes only on a completed PID-1 call: an edge with no completed
PID-1 call keeps the session, whenever an NSM reply would not move it (`observe_session_quiet`).
In the reply-waiting phase a completed release sleep moves the session to the reply frame's
`.sending` phase on a zero result, keeps it on `-4`, and pauses it otherwise
(`observe_release_completion`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (feed_def modifyAttempt_def requestStep_def fileStep_def
  modifyAttempt_active modifyAttempt_session inv_bind_forIn inv_ite inv_pure inv_have inv_have_jp0 inv_have_jp1)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

theorem acceptBytes_session (a : Monitor) (bs : ByteArray) : (acceptBytes a bs).session = a.session := by
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first | rfl | exact modifyAttempt_session _ _

theorem feed_session (a : Monitor) (input : Input) : (Feed a input).session = step a.session input := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals (try simp only [modifyAttempt_session, pure])

theorem no_result {e : Edge} {c : Call} {n : Int}
    (res : ∀ c, e.call = some c → c.tid = pid1 → c.result = none)
    (hc : e.call = some c) (ht : ¬(c.tid != pid1) = true) (hn : c.result = some n) : False := by
  have r := res c hc (by simpa using ht)
  rw [r] at hn
  cases hn

/-- The session of a monitor is `S`. -/
def SesIs (S : Session) (b : Monitor) : Prop := b.session = S

set_option maxHeartbeats 4000000 in
/-- An edge with no completed PID-1 call keeps the session, when NSM replies would not move it. -/
theorem observe_session_quiet {model : Model} {a : Monitor} {e : Edge}
    (nsm : ∀ raw, step a.session (.nsm raw) = a.session)
    (res : ∀ c, e.call = some c → c.tid = pid1 → c.result = none) :
    (observe model a e).session = a.session := by
  suffices key : ∀ S, a.session = S → (∀ raw, step S (.nsm raw) = S) → SesIs S (observe model a e) from
    key _ rfl nsm
  intro S h nsmS
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn (P := SesIs S) _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact (acceptBytes_session _ _).trans (show _ = S from hb)
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn (P := SesIs S) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        show (Feed b' (.nsm raw)).session = S
        rw [feed_session, show b'.session = S from hb', nsmS]
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | exact hb
          | exact (no_result res ‹_› ‹_› ‹_›).elim
          | (apply_assumption)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ hb
      · exact hJ _ _ hb

end ProvableZdr.Gate.Proof.Sub.SealSite
