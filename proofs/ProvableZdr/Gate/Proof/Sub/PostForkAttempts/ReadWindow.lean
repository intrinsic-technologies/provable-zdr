import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ParentHistory
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.CallLifetime
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepareAttempts

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch

/-- Once the wait is recorded, the group and task have left the process domain. A
subsequent PID-1 read cannot complete a previously unfinished SIGKILL cut. -/
theorem readCut {h s w i q e c tid} (inv : Invariant installed h s w)
    (source : e.before = s) (cs : CallStep h e c i q) (nr : c.nr = 0)
    (waited : q.waited.isSome = true) (child : q.child = some tid) (xs : List Edge) :
    deadlinePrefix tid (xs ++ [e]) = deadlinePrefix tid xs := by
  have alone : outstandingChild h = none := by
    rw [Proof.Launch.outstandingChild_eq_active installed h inv.endpoint.monitor]
    simp [Proof.Launch.activeChild,cs.active.1,cs.active.2,waited]
  have lo := ((inv.endpoint.refined.attempts.processes i q cs.active.2).child tid child).1
  have other : tid ≠ pid1 := by intro eq; have one : tid.val = 1 := congrArg Tid.val eq; omega
  have gone : e.before.external.task? tid = none := source ▸
    MTruncate.alone_task (alone ▸ inv.endpoint.refined.lifetime.domain) other
  unfold deadlinePrefix
  apply (privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.cut_append) (xs := xs) (e := e)
  · change (!e.call.any _) = true
    simp [cs.call,nr]
  · change (!(((e.before.external.task? tid).any (fun t => t.exitWork.isNone) && _) && _)) = true
    rw [gone]
    rfl

/-- Every projection identifies the monitored output pipe. -/
theorem projectionSink {tr q run} (proj : childProjection tr q = some run) :
    q.pipes[1]? = some run.sink := by
  unfold childProjection at proj
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at proj
  obtain ⟨_,_,_,_,_,atSink,h⟩ := proj
  split at h
  · simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨_,_,rfl⟩ := h; exact atSink
  · cases h; exact atSink

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
