import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Rows
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ForkPeers
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch

private theorem task_member {s u : KernelData} (parent : Pid1ProcessFacts s) {t}
    (peer : t ≠ pid1 → u.task? t = s.task? t) (found : t ∈ u.tasks) : t ∈ s.tasks := by
  apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
  change (s.task? t).isSome = true
  by_cases init : t = pid1
  · obtain ⟨_,hit,_⟩ := parent.task
    simp [init,hit]
  · rw [← peer init]
    exact Std.TreeMap.mem_iff_isSome_getElem?.mp found

private theorem group_member {s u : KernelData} {p}
    (peer : u.process? p = s.process? p) (found : p ∈ u.processes) : p ∈ s.processes := by
  apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
  change (s.process? p).isSome = true
  rw [← peer]
  exact Std.TreeMap.mem_iff_isSome_getElem?.mp found

/-- A positive fork adds only the child named by the observed result. An allocation error
preserves the childless domain. -/
theorem forkLifetime {h s w d u es c n i q} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (cs : CallStep h ⟨s,d,u,es⟩ c i q) (nr : c.nr = 57) (value : c.result = some n)
    (nonzero : n ≠ 0) (child : q.child = none) (parent : ParentInWindow h ⟨s,d,u,es⟩) :
    ChildLifetime (h ++ [⟨s,d,u,es⟩]) u := by
  have prior : outstandingChild h = none := by
    rw [Proof.Launch.outstandingChild_eq_active installed h inv.endpoint.monitor]
    simp [Proof.Launch.activeChild,cs.active.1,cs.active.2,child]
  by_cases pos : 0 < n
  · let tid : Tid := ⟨n.toNat⟩
    have returned : c.result = some (Int.ofNat tid.val) := by
      rw [value]; congr 1; exact (Int.toNat_of_nonneg (by omega)).symm
    have positive : 0 < tid.val := by dsimp [tid]; omega
    obtain ⟨tasks,groups⟩ := HandlerWalks.fork_insertions inv mi step cs.call cs.tid nr returned
    apply ChildLifetime.fork (e := ⟨s,d,u,es⟩) inv.endpoint.refined.lifetime prior cs.call cs.tid nr positive returned
    · intro t present
      by_cases same : t = tid
      · exact .inl same
      · exact .inr (task_member inv.endpoint.pid1Process (tasks t same) present)
    · intro p present
      by_cases same : p = tid.toProcessId
      · exact .inl same
      · exact .inr (group_member (groups p same) present)
    · apply parent tid
      simp [outstandingChild_snoc,childAfter,cs.call,cs.tid,nr,value,pos,tid]
  · have neg : n < 0 := by omega
    obtain ⟨tasks,groups⟩ := HandlerWalks.fork_failure inv mi step cs.call cs.tid nr value neg
    apply ChildLifetime.advance (e := ⟨s,d,u,es⟩) inv.endpoint.refined.lifetime
    · simp [childAfter,cs.call,cs.tid,nr,value,pos]
    · exact fun t => task_member inv.endpoint.pid1Process (tasks t)
    · exact fun p => group_member (groups p)
    · intro _ tracked
      simp [prior] at tracked

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
