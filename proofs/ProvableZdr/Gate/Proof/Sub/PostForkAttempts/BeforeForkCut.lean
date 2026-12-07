import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ForkReader
import ProvableZdr.Gate.Proof.FaithfulFacts
import ProvableZdr.Gate.Contracts.Launch.MarkerControl

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser Pid1OpenSites

/-- An interleaving witness in the cut lies in the suffix after the fork, with
its later selected child edge still in that same suffix. -/
theorem cutBetween {tr q tid z} {early suffix : List Edge}
    (split : attemptEdges tr q = early ++ suffix) (quiet : ∀ x ∈ early, executed x tid = false)
    (before : beforeChild tr q tid z) : ∃ l mid next r,
    suffix = l ++ z :: (mid ++ next :: r) ∧ childSelected tid next = true := by
  let edges := attemptEdges tr q
  let cut := (deadlinePrefix tid edges).getD edges
  let skip := fun x : Edge => !executed x tid
  obtain ⟨pre,mid,next,post,turns,_,picked⟩ := before
  change (cut.dropWhile skip).drop 1 = pre ++ z :: (mid ++ next :: post) at turns
  have cutPrefix : cut <+: edges := by
    cases eq : deadlinePrefix tid edges with
    | none => simp [cut,eq]
    | some part =>
      simp only [cut,eq,Option.getD_some]
      exact List.prefix_iff_eq_take.mpr (deadlinePrefix_cut eq).1
  have earlyPrefix : early <+: edges := ⟨suffix,split.symm⟩
  have hidden : ∀ x ∈ early, skip x := fun x hx => by simp [skip,quiet x hx]
  rcases List.prefix_or_prefix_of_prefix cutPrefix earlyPrefix with short | ⟨body,bodyEq⟩
  · have all : ∀ x ∈ cut, skip x := fun x hx => hidden x (short.subset hx)
    have empty : cut.dropWhile skip = [] := by simpa using (List.dropWhile_append_of_pos (l₂ := []) all)
    rw [empty] at turns
    have lengths := congrArg List.length turns
    simp at lengths
  · obtain ⟨end_,whole⟩ := cutPrefix
    have both : early ++ (body ++ end_) = early ++ suffix := by
      rw [← List.append_assoc,bodyEq]
      exact whole.trans split
    have suffixEq := List.append_cancel_left both
    rw [← bodyEq,List.dropWhile_append_of_pos hidden] at turns
    obtain ⟨trim,skipEq⟩ := (List.drop_suffix 1 (body.dropWhile skip)).trans (List.dropWhile_suffix skip)
    have full : body = trim ++ (pre ++ z :: (mid ++ next :: post)) := by rw [← turns,skipEq]
    exact ⟨trim ++ pre,mid,next,post ++ end_,by rw [← suffixEq,full]; simp [List.append_assoc],picked⟩

/-- A collected attempt's pre-wait turns occur strictly after its recorded fork.
The prefix may contain a previous lifetime with the same numeric child identifier. -/
theorem beforeChildAfterFork {h s w i q tid z early f suffix c} (inv : Invariant installed h s w)
    (active : Launch.Active h i q) (child : q.child = some tid)
    (split : attemptEdges (history h) q = early ++ f :: suffix)
    (call : f.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) (before : beforeChild (history h) q tid z) :
    ∃ l mid next r, suffix = l ++ z :: (mid ++ next :: r) ∧ childSelected tid next = true := by
  have lo := ((inv.endpoint.refined.attempts.processes i q active.2).child tid child).1
  have pos : 0 < tid.val := by omega
  have other : tid ≠ pid1 := by intro eq; have one : tid.val = 1 := congrArg Tid.val eq; omega
  have quiet k (lt : k < h.length) := Proof.Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt lt)
  obtain ⟨noFork,_⟩ := Proof.Launch.attempt_fork_window installed (history h) inv.endpoint.monitor
    quiet active.2 split call who nr result pos
  have nonempty : attemptEdges (history h) q ≠ [] := by rw [split]; simp
  have start := Proof.Launch.attempt_begin_no_child installed (history h) inv.endpoint.monitor quiet active.2 nonempty
  obtain ⟨base,tail,hist,baseEq,_,_⟩ := KfSigkill.site inv active.2 split call who nr result pos
  have none_ := MarkerHistory.before_fork (hist ▸ inv) other (baseEq ▸ start) noFork
  apply cutBetween (early := early ++ [f]) (by simpa using split) _ before
  intro x mem
  rcases List.mem_append.mp mem with old | last
  · exact none_ x old
  · cases List.mem_singleton.mp last
    exact MarkerHistory.parent_call call who other

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
