import ProvableZdr.Gate.Proof.Files.ForkHistory
import ProvableZdr.Gate.Contracts.Attempt.Observe
import ProvableZdr.Gate.Proof.ReceiveWeightsWrite

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser
open ProvableZdr.Gate.Contracts.Attempt
set_option maxRecDepth 8192

private theorem active_post {a : Monitor} (inv : MInv a) {i} (active : a.active = some i) : PostLaunchMonitor a := by
  obtain ⟨q,_,phase⟩ := inv.active i active
  unfold PostLaunchMonitor
  cases ph : a.session.phase <;> simp only [ph,PhaseOk] at phase <;> simp only [PostLaunch] <;> try contradiction <;> try exact True.intro
  case sending f next =>
    have ok := phase.2.1
    cases next <;> simp [NextOk,PostLaunch] at ok ⊢

set_option maxHeartbeats 1600000 in
/-- After observing an accepted PID-1 pipe2, fork, wait4 or kill call, the
monitor is in a post-launch phase. This includes a call that is still
blocked. The active-attempt check follows this edge’s VSOCK and NSM events. -/
theorem observed_attempt_call_post (model : Model) (a : Monitor) (e : Edge) {c}
    (inv : MInv a) (call : e.call = some c) (pid : c.tid = pid1)
    (number : c.nr = 57 ∨ c.nr = 293 ∨ c.nr = 61 ∨ c.nr = 62)
    (valid : (observe model a e).valid = true) : PostLaunchMonitor (observe model a e) := by
  unfold observe at valid ⊢
  dsimp only [Id.run,pure,bind] at valid ⊢
  generalize output : forIn (m := Id) (e.events.filterMap model.vsock.output) a _ = b at valid ⊢
  have outputs : MInv b := by
    rw [← output]
    apply inv_forIn _ _ _ inv
    intro ev state prior
    try simp only []
    repeat' split
    all_goals first | exact prior | exact prior.congr rfl rfl rfl | exact prior.acceptBytes _
  let reqs := (model.nsm.observe e).1
  let replies := (model.nsm.observe e).2
  by_cases queries : (!reqs.isEmpty) = true
  all_goals first | rw [ite_eq_left queries] at valid ⊢ | rw [ite_eq_right queries] at valid ⊢
  all_goals
    generalize nsm : forIn (m := Id) replies _ _ = next at valid ⊢
    have checked : MInv next := by
      rw [← nsm]
      apply inv_forIn
      · exact outputs.congr rfl rfl rfl
      · intro raw state good
        exact MInv.feed_harmless (input := .nsm raw) good trivial
    clear output nsm
    rw [call] at valid ⊢
    cases active : next.active with
    | none =>
      rcases number with h | h | h | h <;> simp [active,pid,h] at valid
    | some i =>
      have late := active_post checked active
      obtain ⟨q,pos,_⟩ := checked.active i active
      rcases number with h | h | h | h <;>
        simp [pid,h,active,pos] at valid ⊢
      all_goals
        repeat' first
          | (with_reducible exact late)
          | apply request_step_post
          | (with_reducible apply feed_late)
          | (with_reducible apply modify_late)
          | (apply (show ∀ (c : Prop) [Decidable c] (x y : Monitor), PostLaunchMonitor x → PostLaunchMonitor y → PostLaunchMonitor (if c then x else y) from fun _ _ _ _ hx hy => by split <;> assumption))
          | (split)
          | contradiction

end ProvableZdr.Gate.Proof.Files
