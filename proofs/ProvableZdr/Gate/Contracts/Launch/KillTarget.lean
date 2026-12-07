import ProvableZdr.Gate.Contracts.Launch.KillObserve

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Recover the refinement's active-attempt witness and the actual signal
from an observed parent kill, for both kinds of completion. -/
theorem observed_kill_target {h w} {e : Edge} {c : Call}
    (inv : Invariant installed h e.before w) (seen : e.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 62) :
    ActiveKillTarget installed h e.before c.args.arg1 ∧ c.args.arg2 = 9 := by
  obtain ⟨s,d,u,es⟩ := e
  have cut := inv.endpoint.refined.kill
  cases d <;> try contradiction
  case reply answers =>
    cases cur : s.external.current with
    | none => simp [Edge.call,cur] at seen
    | some tid =>
      cases found : s.external.pendingSyscall? tid with
      | none => simp [Edge.call,cur,found] at seen
      | some ref =>
        simp [Edge.call,cur,found] at seen
        subst c
        change tid = pid1 at who
        subst tid
        have pending := ref.pending
        change ref.task.phase.syscallEntry?.isSome = true at pending
        have phase : ref.task.phase = .syscall ref.entry := by
          cases ph : ref.task.phase <;> simp [Task.Phase.syscallEntry?,ph] at pending
          simp [KernelData.PendingSyscall.entry,ph,Task.Phase.syscallEntry?]
        exact cut.pending ref.task ref.entry (Option.get_mem ref.present) (Or.inl phase) nr
  case resume tid answers =>
    cases found : s.external.task? tid with
    | none => simp [Edge.call,found] at seen
    | some t =>
      cases ph : t.phase <;> simp [Edge.call,found,ph] at seen
      subst c
      change tid = pid1 at who
      subst tid
      exact cut.pending t _ found (Or.inr ⟨_,ph⟩) nr

end ProvableZdr.Gate.Proof
