import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.LastRead

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser

private def indexed (r : OpenFileId) (id : PipeId) (xs : List Edge) : List (Nat × ByteArray) :=
  xs.zipIdx.filterMap fun (e,j) => (sinkRead? r id e).map fun bs => (j,bs)

private theorem snocInduction {α : Type} {motive : List α → Prop}
    (nil : motive []) (append_singleton : ∀ xs x, motive xs → motive (xs ++ [x]))
    (xs : List α) : motive xs := by
  have rev (ys : List α) : motive ys.reverse := by
    induction ys with
    | nil => exact nil
    | cons a ys ih => simpa only [List.reverse_cons] using append_singleton ys.reverse a ih
  simpa using rev xs.reverse

/-- Locate the last counted read at its actual list position, and identify all
edges strictly after that position as skipped reads. -/
private theorem indexedLast {r id j bs} (xs : List Edge)
    (last : (indexed r id xs).getLast? = some (j,bs)) :
    ∃ l z t, xs = l ++ z :: t ∧ l.length = j ∧ sinkRead? r id z = some bs ∧
      ∀ y ∈ t, sinkRead? r id y = none := by
  induction xs using snocInduction with
  | nil => cases last
  | append_singleton xs x ih =>
    cases hit : sinkRead? r id x with
    | none =>
      have old := ih (by simpa [indexed,List.zipIdx_append,hit] using last)
      obtain ⟨l,z,t,cut,len,read,none_⟩ := old
      refine ⟨l,z,t ++ [x],by simp [cut,List.append_assoc],len,read,?_⟩
      intro y hy
      rcases List.mem_append.mp hy with earlier | end_
      · exact none_ y earlier
      · exact (List.mem_singleton.mp end_) ▸ hit
    | some b =>
      have end_ : some (xs.length,b) = some (j,bs) := by
        simpa [indexed,List.zipIdx_append,hit] using last
      cases Option.some.inj end_
      exact ⟨xs,x,[],rfl,rfl,hit,by simp⟩

theorem lastReadPosition {tr q r id j bs} (last : (drainReads tr q r id).getLast? = some (j,bs)) :
    ∃ l z t, attemptEdges tr q = l ++ z :: t ∧ l.length = j ∧ sinkRead? r id z = some bs ∧
      ∀ y ∈ t, sinkRead? r id y = none := indexedLast _ last

theorem noReadAt {tr q r id} (empty : drainReads tr q r id = []) :
    ∀ z ∈ attemptEdges tr q, sinkRead? r id z = none := by
  intro z hz
  obtain ⟨l,t,cut⟩ := List.append_of_mem hz
  cases hit : sinkRead? r id z with
  | none => rfl
  | some bs =>
    have member : (l.length,bs) ∈ drainReads tr q r id := by
      simp [drainReads,cut,List.zipIdx_append,List.zipIdx_cons,hit]
    simp [empty] at member

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
