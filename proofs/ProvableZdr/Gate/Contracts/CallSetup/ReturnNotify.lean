import ProvableZdr.Gate.Contracts.CallSetup.SyscallResume
import LinuxUserProofs.Step.Tasks

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

private theorem modified_notify_clear (k : KernelData) (tid : Tid) (f : Task → Task)
    (clear : ∀ t, (f t).rseqNotify = false) {t : Task}
    (found : (k.modifyTask tid f).task? tid = some t) : t.rseqNotify = false := by
  simp only [task?_modifyTask,ite_true] at found
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp found
  exact clear a

private theorem refreshed_notify_clear {k u : KernelData} {tid : Tid}
    (ran : Rseq.refresh k tid = .ok u) (t : Task) (found : u.task? tid = some t) :
    t.rseqNotify = false := by
  unfold Rseq.refresh at ran
  cases source : k.task? tid with
  | none => simp [source,pure,Except.pure] at ran; subst u; rw [source] at found; contradiction
  | some task =>
    cases registered : task.rseq with
    | none =>
      cases flag : task.rseqNotify <;> simp [source,registered,flag,pure,Except.pure] at ran <;> subst u
      · exact (Option.some.inj (source.symm.trans found)) ▸ flag
      · exact modified_notify_clear _ _ Rseq.clear (fun _ => rfl) found
    | some reg =>
      simp only [source,registered,bind,Except.bind,pure,Except.pure,throw] at ran
      repeat' first | contradiction | split at ran
      all_goals cases ran
      exact modified_notify_clear _ _ _ (fun _ => rfl) found

/-- Successful return-to-user work clears the selected task's rseq notification
even when Linux actually refreshed a registered area in this transition. -/
theorem user_return_notify_clear {tid : Tid} {result : Step.Result} {u es task}
    (done : Rseq.onUserReturn tid result = .next u es) (selected : u.external.current = some tid)
    (present : u.external.task? tid = some task) (user : task.phase = .user) : task.rseqNotify = false := by
  cases result with
  | next s events =>
    simp only [Rseq.onUserReturn] at done
    cases updated : Rseq.refreshIfNotified s.external tid with
    | error why => rw [updated] at done; cases why <;> contradiction
    | ok k =>
      rw [updated] at done
      cases done
      unfold Rseq.refreshIfNotified at updated
      split at updated
      · exact refreshed_notify_clear updated task present
      · rename_i off
        cases updated
        have quiet : s.external.current = some tid → task.rseqNotify = false := by
          simpa [present,user,Task.Phase.isUser] using off
        exact quiet selected
  | _ => contradiction

theorem deliver_signals_notify_clear {p s tid events interrupted growths u es task}
    (done : Engine.deliverSignals p s tid events interrupted growths = .next u es)
    (selected : u.external.current = some tid) (present : u.external.task? tid = some task)
    (user : task.phase = .user) : task.rseqNotify = false :=
  user_return_notify_clear done selected present user

end ProvableZdr.Gate.Proof.CallSetup
