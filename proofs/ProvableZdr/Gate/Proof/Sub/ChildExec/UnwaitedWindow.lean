import ProvableZdr.Gate.Proof.Sub.ChildExec.Unreaped
import ProvableZdr.Gate.Contracts.Attempt.History

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Attempt

/-- While the active child still has a task, every earlier row of the same request
between its birth and the current cut has an empty wait field. -/
theorem unwaitedWindow {h s w tid task i q} (inv : Invariant installed h s w)
    (other : tid ≠ pid1) (found : s.external.task? tid = some task)
    (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
    (child : q.child = some tid) {j : Nat} (first : q.beginAt + 1 ≤ j) (bound : j ≤ h.length)
    {atCut : Attempt} (saved : (monAt installed (h.take j)).attempts[i]? = some atCut) :
    atCut.waited = none := by
  cases waited : atCut.waited with
  | none => rfl
  | some status =>
    exfalso
    have quiet : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
      fun k lt => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt lt)
    have valid := inv.endpoint.monitor
    have open_ := ((Launch.strictWindowInv_monAt installed h quiet).win.open_iff _ _ row).2 active
    obtain ⟨last,atEnd,beginEq⟩ := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
      ProvableZdr.Gate.Proof.Launch.attempt_persists) installed h valid quiet bound saved h.length bound (Nat.le_refl _)
    rw [List.take_length,row] at atEnd
    cases atEnd
    obtain ⟨pre,f,suffix,fc,split,_,forkCall,parent,number,born⟩ := forked_attempt_suffix inv row child
    have big := ((inv.endpoint.refined.attempts.processes i q row).child tid child).1
    obtain ⟨_,_,_,_,_,before,afterFork⟩ := Launch.attempt_fork_window installed (history h)
      valid quiet row split forkCall parent number born (by omega)
    obtain ⟨n,e,c,_,kid,lo,_,_,pos,call,who,nr,childAt,result,arg,_⟩ :=
      ((recAt_monitor installed (history (h.take j))).1.wit i atCut saved).waited status waited
    have rel : q.beginAt + 1 + (j - (q.beginAt + 1)) = j := by omega
    have childEq : kid = tid := by
      by_cases early : j - (q.beginAt + 1) ≤ pre.length
      · obtain ⟨prior,hprior,noChild⟩ := before _ early
        rw [rel,saved] at hprior
        cases hprior
        rw [noChild] at childAt
        contradiction
      · have len : h.length - (q.beginAt + 1) = pre.length + 1 + suffix.length := by
          have size := congrArg List.length split
          simpa [attemptEdges,history,open_,Nat.min_eq_right (by omega : h.length ≤ h.length + 1),
            List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using size
        have index : q.beginAt + 1 + pre.length + 1 + (j - (q.beginAt + 1 + pre.length + 1)) = j := by omega
        obtain ⟨prior,hprior,_,hasChild⟩ := afterFork (j - (q.beginAt + 1 + pre.length + 1)) (by omega)
        rw [index,saved] at hprior
        cases hprior
        exact Option.some.inj (childAt.symm.trans hasChild)
    subst kid
    have jn : n < j := by
      have := (List.getElem?_eq_some_iff.mp pos).1
      simpa [history,List.length_take, Nat.min_eq_left bound] using this
    have inH : h[n]? = some e := (List.getElem?_take_of_lt jn).symm.trans pos
    have inside := (privconst% ProvableZdr.Gate.Contracts.Attempt.History ProvableZdr.Gate.Contracts.Attempt.inAttempt)
      (tr := history h) (q := q) (by omega : q.beginAt < n) (by simp [open_]) inH
    exact unreapedExact inv other found active row child inside call who nr arg result

end ProvableZdr.Gate.Proof.Sub.ChildExec
