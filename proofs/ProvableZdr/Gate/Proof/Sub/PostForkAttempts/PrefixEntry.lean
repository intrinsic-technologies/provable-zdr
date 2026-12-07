import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.FirstUncut

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch

/-- At a cut where the same attempt is active, its start index is unchanged.
Consequently its observer sees exactly the prefix of the final attempt window. -/
theorem activeWindowAt {h s w pre z tail q qz i} (inv : Invariant installed h s w)
    (cut : h = pre ++ z :: tail) (active : Active h i q) (here : Active pre i qz) :
    qz.beginAt = q.beginAt ∧
    attemptEdges (history h) q = attemptEdges (history pre) qz ++ z :: tail := by
  have cutInvs := cutInv inv cut
  obtain ⟨_,_,source,_⟩ := cutInvs
  have startLt := ((ReadParts.strictWindow_of_invariant source).lt i qz here.2).1
  have openZ := ((ReadParts.strictWindow_of_invariant source).win.open_iff i qz here.2).2 here.1
  have openH := ((ReadParts.strictWindow_of_invariant inv).win.open_iff i q active.2).2 active.1
  have take : h.take pre.length = pre := by rw [cut]; simp
  have le : pre.length ≤ h.length := by simp [cut]
  have quiet k (lt : k < h.length) := Proof.Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt lt)
  obtain ⟨last,atLast,same⟩ := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
    ProvableZdr.Gate.Proof.Launch.attempt_persists) installed h inv.endpoint.monitor quiet le
    (take ▸ here.2) h.length le (Nat.le_refl _)
  simp only [List.take_length] at atLast
  cases Option.some.inj (atLast.symm.trans active.2)
  refine ⟨same.symm,?_⟩
  simp only [attemptEdges,openZ,openH,Option.getD_none,
    List.take_of_length_le (Nat.le_succ _),same]
  rw [cut,List.drop_append_of_le_length (by omega)]

/-- The three pipe identifiers belong to the same fork throughout its suffix. -/
theorem forkChannelsAt {h s w i q tid prior fork suffix f l z tail qz}
    (inv : Invariant installed h s w) (active : Active h i q) (child : q.child = some tid)
    (split : attemptEdges (history h) q = prior ++ fork :: suffix) (seen : fork.call = some f)
    (pid : f.tid = pid1) (nr : f.nr = 57) (res : f.result = some (Int.ofNat tid.val))
    (part : suffix = l ++ z :: tail)
    (here : Active (((h.take (q.beginAt + 1) ++ prior) ++ [fork]) ++ l) i qz) : qz.pipes = q.pipes := by
  have begin := ((ReadParts.strictWindow_of_invariant inv).lt i q active.2).1
  have finish := ((ReadParts.strictWindow_of_invariant inv).win.open_iff i q active.2).2 active.1
  have lo := ((inv.endpoint.refined.attempts.processes i q active.2).child _ child).1
  have quiet k (lt : k < h.length) := Proof.Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt lt)
  obtain ⟨_,_,_,_,_,_,rows⟩ := Proof.Launch.attempt_fork_window installed (history h)
    inv.endpoint.monitor quiet active.2 split seen pid nr res (by omega)
  obtain ⟨atL,row,ps,_⟩ := rows l.length (by simp [part])
  let base := h.take (q.beginAt + 1)
  let pre := ((base ++ prior) ++ [fork]) ++ l
  have len : base.length = q.beginAt + 1 := by simp [base]; omega
  have span : pre.length = q.beginAt + 1 + prior.length + 1 + l.length := by
    simp [pre,len,Nat.add_assoc]; omega
  have whole : h = base ++ (prior ++ fork :: suffix) := by
    rw [←split]; simp [attemptEdges,finish,base,List.take_of_length_le (Nat.le_succ h.length)]
  have cut : h = pre ++ z :: tail := by simpa [pre,part,List.append_assoc] using whole
  have take : h.take pre.length = pre := by rw [cut]; simp
  change (monAt installed (h.take _)).attempts[i]? = some atL at row
  rw [← span,take] at row
  exact Option.some.inj (row.symm.trans here.2) ▸ ps

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
