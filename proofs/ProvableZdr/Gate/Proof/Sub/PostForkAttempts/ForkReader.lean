import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReaderKey

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude Pid1OpenSites

/-- The final output slot has remained open since the allocation before this fork.
Every state in the fork's suffix has that same numbered slot, key, and access mode. -/
theorem slotAndNoCloseAfterFork {h s w i q tid sink fd key st prior fork suffix c}
    (inv : Invariant installed h s w) (active : Launch.Active h i q) (child : q.child = some tid)
    (output : q.pipes[1]? = some sink) (slot : PipeSlot s fd key sink st)
    (split : attemptEdges (history h) q = prior ++ fork :: suffix)
    (call : fork.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) :
    ∀ z ∈ suffix, PipeSlot z.before fd key sink st ∧ ¬ Pid1FdSources.PipeLifetime.Closed fd z := by
  have lo := ((inv.endpoint.refined.attempts.processes i q active.2).child tid child).1
  have pos : 0 < tid.val := by omega
  obtain ⟨ip,op,sp,shape,_,_,_⟩ := readPipeSnapshot inv active child
  have marker : q.pipes[2]? = some sp := by rw [← Array.getElem?_toList,shape]; rfl
  have quiet k (lt : k < h.length) := Proof.Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt lt)
  obtain ⟨_,_,_,j,_,birth,_,event,_,_,before,_,out,atBirth,seen,pid,num,made,_⟩ :=
    Proof.Launch.attempt_pipes_birth installed (history h) inv.endpoint.monitor quiet
      active.2 split call who nr result pos marker
  cases Option.some.inj (out.symm.trans output)
  obtain ⟨bytes,file,_,word,look,tg⟩ := Marker.created_descriptor num made
  rw [pid] at word look
  obtain ⟨initial,rd⟩ := slotOfFile look tg rfl
  have finish := ((ReadParts.strictWindow_of_invariant inv).win.open_iff i q active.2).2 active.1
  let base := h.take (q.beginAt + 1)
  have whole : h = base ++ (prior ++ fork :: suffix) := by
    rw [← split]
    simp [attemptEdges,finish,base,List.take_of_length_le (Nat.le_succ h.length)]
  obtain ⟨bound,atJ⟩ := List.getElem?_eq_some_iff.mp atBirth
  let p := base ++ prior.take j
  let rest := prior.drop (j+1)
  have priorEq : prior = prior.take j ++ birth :: rest := by
    rw [← atJ, ← List.drop_eq_getElem_cons bound]
    exact (List.take_append_drop j prior).symm
  have cut : h = p ++ birth :: (rest ++ fork :: suffix) := by
    calc h = base ++ (prior ++ fork :: suffix) := whole
      _ = base ++ ((prior.take j ++ birth :: rest) ++ fork :: suffix) := congrArg (fun xs => base ++ (xs ++ fork :: suffix)) priorEq
      _ = _ := by simp [p,List.append_assoc]
  have within := (ReadParts.strictWindow_of_invariant inv).lt i q active.2
  have inside : q.beginAt < p.length := by simp [p,base]; omega
  obtain ⟨born,keep⟩ := slotAtAllocation inv active child slot cut inside seen pid made word rd.key
  intro z mem
  obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
  let mid := rest ++ fork :: l
  have boundary : h = (p ++ birth :: mid) ++ z :: r := by simpa [mid,List.append_assoc] using cut
  obtain ⟨_,_,beforeZ,_⟩ := cutInv inv boundary
  refine ⟨?_,keep z (by simp)⟩
  exact slotHistory beforeZ born.slot (fun x member => keep x (by
    change x ∈ rest ++ fork :: (l ++ z :: r)
    rw [show rest ++ fork :: (l ++ z :: r) = mid ++ z :: r by simp [mid]]
    exact List.mem_append_left _ member))

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
