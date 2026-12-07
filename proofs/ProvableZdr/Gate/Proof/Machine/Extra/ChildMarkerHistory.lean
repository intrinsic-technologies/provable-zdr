import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrack
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
import ProvableZdr.Gate.Contracts.Launch.MarkerImage
import ProvableZdr.Gate.Contracts.Launch.StatusCut

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser

/-- The fork immediately after a child-free prefix is the tracked birth.
The uninterrupted prefix condition rules out an earlier use of the same TID. -/
theorem birth_at_fork {pre : List Edge} {f : Edge} {tid c} (track : ChildTrack rules (pre ++ [f]) f.after)
    (empty : outstandingChild pre = none) (call : f.call = some c) (who : c.tid = pid1) (fork : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) (positive : 0 < tid.val) : ∃ p, Birth pre f tid p := by
  have last : outstandingChild (pre ++ [f]) = some tid := by
    simp [outstandingChild_snoc,childAfter,call,who,fork,result,Nat.ne_of_gt positive]
  obtain ⟨before,edge,tail,p,ph,cut,birth,live,walk⟩ := track.2 tid last
  rcases List.eq_nil_or_concat tail with rfl | ⟨xs,x,rfl⟩
  ·
    change pre ++ [f] = before ++ [edge] at cut
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp cut
    exact ⟨p,birth⟩
  · simp only [List.concat_eq_append] at cut live
    have same : pre ++ [f] = ((before ++ [edge]) ++ xs) ++ [x] := by simpa [List.append_assoc] using cut
    have earlier := (List.append_singleton_inj.mp same).1
    have there := live xs.length (by simp)
    rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length,← earlier,empty] at there
    contradiction

/-- Coordinates at every cut of the original attempt after its fork. -/
private theorem take_after_fork {tr : Trace} {q : Attempt} {n base prior f suffix}
    (window : attemptEdges tr q = prior ++ f :: suffix) (endAt : n = q.finishAt.getD tr.edges.length + 1)
    (baseAt : base = (tr.edges.take n).take (q.beginAt+1))
    (hist : tr.edges = base ++ prior ++ f :: (suffix ++ tr.edges.drop n)) {k} (bound : k ≤ suffix.length) :
    tr.edges.take (q.beginAt + 1 + prior.length + 1 + k) = ((base ++ prior) ++ [f]) ++ suffix.take k := by
  have inside : q.beginAt + 1 < (tr.edges.take n).length := by
    apply Nat.lt_of_not_ge
    intro bad
    have none := List.drop_eq_nil_of_le bad
    rw [attemptEdges,← endAt,none] at window
    simp at window
  have size : base.length = q.beginAt+1 := by rw [baseAt,List.length_take,Nat.min_eq_left (Nat.le_of_lt inside)]
  let front := (base ++ prior) ++ [f]
  have len : front.length = q.beginAt + 1 + prior.length + 1 := by simp [front,size,Nat.add_assoc]
  have split : tr.edges = front ++ (suffix ++ tr.edges.drop n) := by simpa [front,List.append_assoc] using hist
  rw [← len,split,List.take_length_add_append,List.take_append_of_le_length bound]

/-- The active monitor entry at the first post-fork cut and the track's
birth entry are the same. Thus both pipe identities belong to this attempt. -/
theorem marker_birth {tr : Trace} {q : Attempt} {idx n : Nat} {tid : Tid} {base prior : List Edge} {f : Edge} {suffix : List Edge} {c : Call} {status : PipeId}
    (track : ChildTrack rules ((base ++ prior) ++ [f]) f.after) (empty : outstandingChild (base ++ prior) = none)
    (valid : (monAt installed tr.edges).valid = true)
    (quiet : ∀ k < tr.edges.length, Launch.Send82Quiet (monAt installed (tr.edges.take k)))
    (index : (monAt installed tr.edges).attempts[idx]? = some q)
    (window : attemptEdges tr q = prior ++ f :: suffix) (endAt : n = q.finishAt.getD tr.edges.length + 1)
    (baseAt : base = (tr.edges.take n).take (q.beginAt+1))
    (hist : tr.edges = base ++ prior ++ f :: (suffix ++ tr.edges.drop n))
    (call : f.call = some c) (who : c.tid = pid1) (fork : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) (positive : 0 < tid.val)
    (recorded : q.pipes[2]? = some status) (nonempty : 0 < suffix.length) :
    Llama2c.pipeBytes f.after status = [] ∧ q.pipes[1]? ≠ some status := by
  obtain ⟨p,born⟩ := birth_at_fork track empty call who fork result positive
  obtain ⟨_,_,_,_,⟨q0,active,record,_,_,output,marker⟩,_,_,_,different,_,_,_,_,_,_,_,_,_,fresh,_⟩ := born
  obtain ⟨_,_,_,_,activeAt,_,pipesAt⟩ := Launch.attempt_fork_window installed tr valid quiet index window call who fork result positive
  have cut := take_after_fork window endAt baseAt hist (k := 0) (Nat.zero_le _)
  simp only [Nat.add_zero,List.take_zero,List.append_nil] at cut
  have atIdx := (activeAt (prior.length+1) (by omega)).1
  rw [← Nat.add_assoc,cut,active] at atIdx
  cases Option.some.inj atIdx
  obtain ⟨after,lookup,pipes,_⟩ := pipesAt 0 (Nat.zero_le _)
  simp only [Nat.add_zero,cut] at lookup
  cases Option.some.inj (record.symm.trans lookup)
  rw [pipes,recorded] at marker
  cases Option.some.inj marker
  rw [pipes] at output
  exact ⟨fresh,fun same => different (Option.some.inj (same.symm.trans output))⟩

/-- A marker writer cannot be executing the engine. The suffix window
keeps the active attempt's pipes equal to the ones recorded at birth. -/
theorem marker_before_engine {tr : Trace} {q : Attempt} {idx n : Nat} {tid : Tid} {base prior : List Edge} {f : Edge} {suffix : List Edge} {c : Call} {status : PipeId} {last w}
    (inv : Invariant installed (base ++ prior ++ f :: (suffix ++ tr.edges.drop n)) last w)
    (valid : (monAt installed tr.edges).valid = true)
    (quiet : ∀ k < tr.edges.length, Launch.Send82Quiet (monAt installed (tr.edges.take k)))
    (index : (monAt installed tr.edges).attempts[idx]? = some q)
    (window : attemptEdges tr q = prior ++ f :: suffix) (endAt : n = q.finishAt.getD tr.edges.length + 1)
    (baseAt : base = (tr.edges.take n).take (q.beginAt+1))
    (hist : tr.edges = base ++ prior ++ f :: (suffix ++ tr.edges.drop n))
    (call : f.call = some c) (who : c.tid = pid1) (fork : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) (positive : 0 < tid.val) (other : tid ≠ pid1)
    (separate : q.pipes[1]? ≠ some status) {k x} (atEdge : suffix[k]? = some x)
    (record : Contracts.Attempt.preExecObservation tid status x = some .markerWritten) :
    ¬ MarkerHistory.outsideReporter (MarkerHistory.stateAt f.after suffix k) tid := by
  have path := (CallSetup.last_segment inv.reached).2
  rw [(MarkerHistory.stateAt_read path atEdge).1]
  apply MarkerHistory.reporter_at_edge_of_channel (prior := (base ++ prior) ++ [f])
    (tail := tr.edges.drop n) (by simpa only [List.append_assoc,List.singleton_append] using inv) atEdge other record
  intro active found
  have lt := (List.getElem?_eq_some_iff.mp atEdge).1
  obtain ⟨_,_,_,_,activeAt,_,pipesAt⟩ := Launch.attempt_fork_window installed tr valid quiet index window call who fork result positive
  have cut := take_after_fork window endAt baseAt hist (Nat.le_of_lt lt)
  have atIdx := (activeAt (prior.length+1+k) (by omega)).1
  rw [← Nat.add_assoc,← Nat.add_assoc,cut] at atIdx
  obtain ⟨before,lookup,pipes,_⟩ := pipesAt k (Nat.le_of_lt lt)
  rw [cut] at lookup
  simp only [atIdx,Option.bind_some,lookup] at found
  cases found
  exact pipes ▸ separate

end ProvableZdr.Gate.Proof.Extra.ChildTrack
