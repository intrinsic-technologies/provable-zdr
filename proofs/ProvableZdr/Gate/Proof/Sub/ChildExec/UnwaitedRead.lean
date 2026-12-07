import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Observe
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Contracts.Attempt.History

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Attempt
open Pid1OpenSites.Launch
set_option quotPrecheck false
local notation "Req" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed

/-- A successful pipe read by PID 1 before the recorded wait makes the monitor
invalid. The socket and NSM loops preserve the active request used by the check. -/
theorem invalid_unwaited_read {a : Monitor} {i : Nat} {q : Attempt} {e : Edge}
    {c : Call} {file : OpenFile} {pipe : PipeId} {n : Int}
    (active : a.active = some i) (row : a.attempts[i]? = some q) (unwaited : q.waited = none)
    (seen : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 0)
    (opened : e.callFile c = some file) (target : file.target = .pipe pipe)
    (returned : c.result = some n) (nonnegative : 0 ≤ n) :
    (observe installed a e).valid = false := by
  have peer := peer_pipe e.before target
  let holds := fun (x : Monitor) => x.active = some i ∧ x.attempts[i]? = some q
  have init : holds a := ⟨active,row⟩
  unfold observe
  cases pair : installed.nsm.observe e with
  | mk reqs replies =>
    dsimp only [Id.run,bind,pure]
    generalize first : (forIn (e.events.filterMap installed.vsock.output) a _ : Id Monitor) = b
    have kept : holds b := by
      rw [← first]
      apply inv_forIn _ _ _ init
      intro op x hx
      cases op <;> try exact hx
      rename_i id bytes
      by_cases bad : (x.terminalKill || ((e.call.bind e.callFile).bind installed.vsock.socketId) != some id) = true
      · simpa only [bad,ite_true,ForInStep.value,holds] using hx
      · simpa [bad,seen,opened,peer,ForInStep.value,holds] using hx
    clear first
    have reqStep (x : Monitor) : (Req x q e c n).valid = false := by
      have intr : (n == -4) = false := by rw [beq_eq_false_iff_ne]; omega
      rw [requestStep_def]
      simp [nr,opened,target,intr,Int.not_lt.mpr nonnegative,unwaited]
    by_cases req : (!reqs.isEmpty) = true
    all_goals first | rw [if_pos req] | rw [if_neg req]
    all_goals generalize second : (forIn replies _ _ : Id Monitor) = last
    all_goals
      have finalRow : holds last := by
        rw [← second]
        apply inv_forIn (P := holds)
        · exact kept
        · intro raw x hx
          change holds (Feed x (.nsm raw))
          rw [feed_active hx.1 (by intro _ eq; cases eq)]
          exact hx
      obtain ⟨act,atQ⟩ := finalRow
      simp only [seen,Option.bind_some,opened,peer,who,nr,returned,act,atQ,
        bne_self_eq_false,Option.isNone_some,Nat.reduceBEq,ite_true,ite_false,
        Bool.false_eq_true,Bool.true_and,Bool.false_and,Bool.or_false,Bool.and_false,
        Option.bind_none,Option.pure_def]
      split <;> simp_all [reqStep]

end ProvableZdr.Gate.Proof.Sub.ChildExec
