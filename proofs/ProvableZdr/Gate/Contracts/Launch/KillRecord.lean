import ProvableZdr.Gate.Contracts.Attempt.Request
import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude ProvableZdr.Gate.Proof
set_option quotPrecheck false
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed

private theorem fatal_rows {a : Monitor} {i : Nat} (live : a.active = some i) :
    (Feed a .fatal).attempts = a.attempts := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first | rfl | simp_all

/-- Both deadline and cleanup record the actual return in the same attempt
row, including when the cleanup branch also feeds the fatal transition. -/
theorem kill_record_of_request {a : Monitor} {q : Attempt} {e : Edge} {c : Call}
    {idx : Nat} {tid : Tid} (n : Int)
    (active : a.active = some idx) (row : a.attempts[idx]? = some q)
    (eligible : KillEligible a.session.phase q) (child : q.child = some tid)
    (nr : c.nr = 62) (arg : c.args.arg1 = BitVec.ofNat 64 tid.val) (sig : c.args.arg2 = 9) :
    ((RequestStep a q e c n).attempts[idx]?).bind Attempt.kill = some n := by
  obtain ⟨none,waited,failed,go⟩ := eligible
  by_cases needed : q.cleanupNeeded = true
  · simp [requestStep_def,nr,arg,sig,none,waited,failed,child,needed,fatal_rows,
      modifyAttempt_active,modifyAttempt_get,active,row]
  · obtain impossible | ⟨sleep,keys,i,release,phase⟩ := go
    · contradiction
    · simp [requestStep_def,nr,arg,sig,none,waited,failed,child,needed,phase,sleep,
        modifyAttempt_get,active,row]

end ProvableZdr.Gate.Contracts.Attempt
