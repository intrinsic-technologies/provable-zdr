import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecAttempt
import ProvableZdr.Gate.Contracts.Launch.ExecHistory

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The selected exec is strictly inside the monitored attempt, including
when its projection stopped at a parent deadline. -/
private theorem exec_range {tr q run joint} (projected : childProjection tr q = some run)
    (start : run.jointStart = some joint) :
    q.beginAt + 1 ≤ projectionExecIndex tr q run.tid ∧
      projectionExecIndex tr q run.tid < (tr.edges.take (q.finishAt.getD tr.edges.length + 1)).length := by
  unfold childProjection at projected
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at projected
  obtain ⟨tid,_,source,_,sink,_,projected⟩ := projected
  let es := attemptEdges tr q
  let cut := (deadlinePrefix tid es).getD es
  split at projected
  · simp only [Option.bind_eq_some_iff,Option.some.injEq] at projected
    obtain ⟨_,_,rfl⟩ := projected
    cases start
  next e tail found =>
    have pos : cut.dropWhile (fun e => !executed e tid) = e :: tail := found
    cases projected
    have length := congrArg List.length (List.takeWhile_append_dropWhile (l := cut) (p := fun e => !executed e tid))
    rw [pos,List.length_append,List.length_cons] at length
    have size : cut.length ≤ es.length := by
      cases limit : deadlinePrefix tid es with
      | none => simp [cut,limit]
      | some p =>
        simpa only [cut,limit,Option.getD_some] using Nat.le_of_lt (deadlinePrefix_cut limit).2
    change q.beginAt + 1 ≤ q.beginAt + 1 + (cut.takeWhile (fun x => !executed x tid)).length ∧ q.beginAt + 1 + (cut.takeWhile (fun x => !executed x tid)).length < _
    have width : es.length = (tr.edges.take (q.finishAt.getD tr.edges.length + 1)).length - (q.beginAt+1) := by
      simp only [es,attemptEdges,List.length_drop]
    omega

/-- Every child incarnation still live at this cut was born after the
child-free start of the same attempt. No global uniqueness of TIDs is needed. -/
private theorem fork_after_start {base past pre : List Edge} {f : Edge} {tail tid}
    (cut : base ++ past = pre ++ f :: tail) (empty : outstandingChild base = none)
    (live : ∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some tid) :
    ∃ prior, pre = base ++ prior ∧ past = prior ++ f :: tail := by
  rcases List.append_eq_append_iff.mp cut with yes | ⟨xs,baseAt,body⟩
  · exact yes
  · cases xs with
    | nil =>
      simp only [List.nil_append,List.append_nil] at baseAt body
      exact ⟨[],by simp [baseAt],body.symm⟩
    | cons x xs =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj body
      have atCut := live xs.length (by simp)
      change outstandingChild ((pre ++ [f]) ++ (xs ++ past).take xs.length) = some tid at atCut
      rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length,List.append_assoc,
        List.singleton_append,←baseAt,empty] at atCut
      contradiction

/-- At the exec selected by this projection, the three concrete pipe
descriptions agree with the final attempt's source and sink. -/
theorem stdio_at_projection {tr : Trace} {q : Spec.Gate.Attempt} {idx : Nat} {run : ChildRun}
    {w answers s u es} (valid : (monAt installed tr.edges).valid = true)
    (quiet : ∀ k < tr.edges.length, Launch.Send82Quiet (monAt installed (tr.edges.take k)))
    (index : (monAt installed tr.edges).attempts[idx]? = some q) (projection : childProjection tr q = some run)
    (start : run.jointStart = some u)
    (pos : tr.edges[projectionExecIndex tr q run.tid]? = some ⟨s,.reply answers,u,es⟩)
    (inv : Invariant installed (tr.edges.take (projectionExecIndex tr q run.tid)) s w)
    (mi : MachineInv s) (old : ChildTrack rules (tr.edges.take (projectionExecIndex tr q run.tid)) s)
    (hit : executed ⟨s,.reply answers,u,es⟩ run.tid = true) (step : Engine.step P s (.reply answers) = .next u es) :
    descriptorFile? u run.tid 0 = some (Llama2c.pipeFile run.source 0) ∧
    descriptorFile? u run.tid 1 = some (Llama2c.pipeFile run.sink 1) ∧
    descriptorFile? u run.tid 2 = some (Llama2c.pipeFile run.sink 1) ∧
    MatchedFork (tr.edges.take (projectionExecIndex tr q run.tid)) s idx run := by
  let n := q.finishAt.getD tr.edges.length + 1
  let j := projectionExecIndex tr q run.tid
  let b := q.beginAt + 1
  let base := (tr.edges.take n).take b
  let window := attemptEdges tr q
  let k := j-b
  obtain ⟨lo,hi⟩ := exec_range projection start
  change b ≤ j at lo
  change j < (tr.edges.take n).length at hi
  have bk : b+k = j := by dsimp [k]; omega
  have bl : base.length = b := by simpa only [base,List.length_take] using Nat.min_eq_left (Nat.le_trans lo (Nat.le_of_lt hi))
  have whole : base ++ window = tr.edges.take n := List.take_append_drop b (tr.edges.take n)
  have absolute : (tr.edges.take n)[j]? = some ⟨s,.reply answers,u,es⟩ := by
    rw [List.getElem?_take,ite_eq_left (by simp only [List.length_take] at hi; omega)]
    exact pos
  have atEdge : window[k]? = some ⟨s,.reply answers,u,es⟩ := by
    rw [←whole,List.getElem?_append_right (bl ▸ lo),bl] at absolute
    exact absolute
  have notEmpty : window ≠ [] := fun eq => by simp [eq] at atEdge
  have empty := Launch.attempt_begin_no_child installed tr valid quiet index notEmpty
  change outstandingChild base = none at empty
  have frontCut : tr.edges.take j = base ++ window.take k := by
    have limit : j ≤ n := by simp only [List.length_take] at hi; omega
    have eq := congrArg (List.take j) whole
    rw [List.take_take,Nat.min_eq_left limit] at eq
    rw [←eq,←bk,←bl,List.take_length_add_append]
  obtain ⟨pre,f,tail,p,cut,birth,live,_⟩ := record_at_exec inv mi old hit
  obtain ⟨prior,preAt,past⟩ := fork_after_start (frontCut.symm.trans cut) empty live
  let suffix := tail ++ window.drop k
  have attempt : window = prior ++ f :: suffix := by
    rw [←List.take_append_drop k window,past]; simp [suffix,List.append_assoc]
  have hist : tr.edges = base ++ prior ++ f :: (suffix ++ tr.edges.drop n) := by
    calc
      tr.edges = tr.edges.take n ++ tr.edges.drop n := (List.take_append_drop n tr.edges).symm
      _ = _ := by rw [←whole,attempt]; simp [List.append_assoc]
  obtain ⟨_,positive,⟨args,called⟩,_⟩ := birth
  have before : tr.edges.take j = ((base ++ prior) ++ [f]) ++ suffix.take tail.length := by
    simp only [frontCut,past,suffix,List.take_append_of_le_length (Nat.le_refl _),List.take_length,
      List.append_assoc,List.singleton_append]
  have selected : suffix[tail.length]? = some ⟨s,.reply answers,u,es⟩ := by
    simpa only [suffix,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_drop,Nat.add_zero] using atEdge
  rw [before]
  exact channels_at_projected_exec (before ▸ inv) mi (before ▸ old) valid quiet index projection
    attempt rfl rfl hist called rfl rfl rfl (by omega) selected hit step

end ProvableZdr.Gate.Proof.Extra.ChildTrack
