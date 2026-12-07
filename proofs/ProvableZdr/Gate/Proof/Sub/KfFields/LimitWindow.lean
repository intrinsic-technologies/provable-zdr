import ProvableZdr.Gate.Contracts.Launch.ExecHistory

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser

/-- Every attempt edge strictly before the projection index has no exec by the selected child. -/
theorem before_exec {tr : Trace} {q : Spec.Gate.Attempt} {tid i e}
    (start : q.beginAt + 1 ≤ i) (before : i < projectionExecIndex tr q tid)
    (entry : tr.edges[i]? = some e) : executed e tid = false := by
  let es := attemptEdges tr q
  let cut := (deadlinePrefix tid es).getD es
  let pre := cut.takeWhile fun x => !executed x tid
  let j := i - (q.beginAt+1)
  have lt : j < pre.length := by
    change i < q.beginAt + 1 + pre.length at before
    dsimp [j]; omega
  have obs : pre[j]? = some pre[j] := List.getElem?_eq_getElem lt
  have fromCut : cut[j]? = some pre[j] := by
    obtain ⟨rest,shape⟩ := (List.takeWhile_prefix (fun x => !executed x tid) (l := cut))
    rw [←shape,List.getElem?_append_left (by exact lt)]
    exact obs
  have atAttempt : es[j]? = some pre[j] := by
    cases limit : deadlinePrefix tid es with
    | none => simpa only [cut,limit,Option.getD_none] using fromCut
    | some xs =>
      have hit : xs[j]? = some pre[j] := by simpa only [cut,limit,Option.getD_some] using fromCut
      rw [(deadlinePrefix_cut limit).1,List.getElem?_take] at hit
      split at hit <;> first | exact hit | contradiction
  change ((tr.edges.take _).drop (q.beginAt+1))[j]? = some pre[j] at atAttempt
  rw [List.getElem?_drop,List.getElem?_take] at atAttempt
  have sum : q.beginAt + 1 + j = i := by dsimp [j]; omega
  rw [sum,entry] at atAttempt
  have same : e = pre[j] := by split at atAttempt <;> first | exact Option.some.inj atAttempt | contradiction
  have all : pre.all (fun x => !executed x tid) = true := List.all_takeWhile
  have yes := List.all_eq_true.mp all e (same ▸ List.getElem_mem (l := pre) lt)
  simpa using yes

theorem suffix_before_exec {tr : Trace} {q : Spec.Gate.Attempt} {tid pre prior fork tail}
    (start : q.beginAt + 1 ≤ prior.length + 1)
    (cut : pre = prior ++ fork :: tail)
    (length : pre.length = projectionExecIndex tr q tid)
    (recorded : pre = tr.edges.take pre.length) : ∀ e ∈ tail, executed e tid = false := by
  intro e mem
  obtain ⟨j,hit⟩ := List.getElem?_of_mem mem
  let i := prior.length + 1 + j
  have entry : pre[i]? = some e := by
    rw [cut,List.getElem?_append_right (show prior.length ≤ i by dsimp [i]; omega),
      show i-prior.length = j+1 by dsimp [i]; omega]
    exact hit
  have bounded := (List.getElem?_eq_some_iff.mp entry).1
  have archive : tr.edges[i]? = some e := by
    have inside := congrArg (fun xs : List Edge => xs[i]?) recorded
    simp only [List.getElem?_take, bounded,ite_true] at inside
    exact inside.symm.trans entry
  exact before_exec (by dsimp [i]; omega) (length ▸ bounded) archive

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
