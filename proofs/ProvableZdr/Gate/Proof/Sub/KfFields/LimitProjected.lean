import ProvableZdr.Gate.Proof.Sub.KfFields.LimitImageFacts
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitWindow
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecProjection

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Extra.ChildTrack

/-- At the projection’s first successful exec, the measured rows certify the five successful
setters on the selected child walk. The monitor supplies the fork window and boot supplies the inherited limits. -/
theorem at_projection {tr : Trace} {q : Spec.Gate.Attempt} {idx : Nat} {run : ChildRun} {joint e}
    {w boot pre f tail p} {v : ExecIsolation.ExecRead} {raw ip sp result launch root sys user nrOpen}
    (valid : (monAt installed tr.edges).valid = true)
    (quiet : ∀ k < tr.edges.length, Launch.Send82Quiet (monAt installed (tr.edges.take k)))
    (index : (monAt installed tr.edges).attempts[idx]? = some q) (projection : childProjection tr q = some run)
    (start : run.jointStart = some joint) (pos : tr.edges[projectionExecIndex tr q run.tid]? = some e)
    (inv : Invariant installed (tr.edges.take (projectionExecIndex tr q run.tid)) e.before w)
    (mi : MachineInv e.before)
    (archive : ∀ x ∈ tr.edges.take (projectionExecIndex tr q run.tid), MachineInv x.before)
    (origin : Extra.EngineReplay.Origin (tr.edges.take (projectionExecIndex tr q run.tid)) e.before boot)
    (cut : tr.edges.take (projectionExecIndex tr q run.tid) = pre ++ f :: tail)
    (birth : Birth pre f run.tid p)
    (live : ∀ i ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take i) = some run.tid)
    (walk : Walk rules run.tid p f.after tail (.setup 3) e.before)
    (measured : SiteRows run.tid (tail.filter (isSetter run.tid)) siteValues)
    (growth : Grows e.before.external v.kernel) (holds : v.Holds raw run.tid ip sp result)
    (deployment : launch = Llama2c.deployment boot.limits root sys user nrOpen)
    (creds : v.fresh.credentials = launch.credentials) :
    v.process.limits = launch.inherited.limits ∧ v.launch.secure = launch.secure := by
  let n := q.finishAt.getD tr.edges.length + 1
  let j := projectionExecIndex tr q run.tid
  let b := q.beginAt + 1
  let base := (tr.edges.take n).take b
  let window := attemptEdges tr q
  let k := j-b
  obtain ⟨lo,hi⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildExecProjection ProvableZdr.Gate.Proof.Extra.ChildTrack.exec_range) projection start
  change b ≤ j at lo
  change j < (tr.edges.take n).length at hi
  have bk : b+k = j := by dsimp [k]; omega
  have bl : base.length = b := by simpa only [base,List.length_take] using Nat.min_eq_left (Nat.le_trans lo (Nat.le_of_lt hi))
  have whole : base ++ window = tr.edges.take n := List.take_append_drop b (tr.edges.take n)
  have absolute : (tr.edges.take n)[j]? = some e := by
    rw [List.getElem?_take,ite_eq_left (by simp only [List.length_take] at hi; omega)]
    exact pos
  have atEdge : window[k]? = some e := by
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
  obtain ⟨prior,preAt,past⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildExecProjection
    ProvableZdr.Gate.Proof.Extra.ChildTrack.fork_after_start) (frontCut.symm.trans cut) empty live
  let suffix := tail ++ window.drop k
  have attempt : window = prior ++ f :: suffix := by
    rw [←List.take_append_drop k window,past]; simp [suffix,List.append_assoc]
  obtain ⟨args,called⟩ := birth.2.2.1
  have noFork := (Launch.attempt_fork_window installed tr valid quiet index attempt called rfl rfl rfl
    (Nat.zero_lt_of_lt birth.2.1)).2.2.2.1
  have size : (tr.edges.take j).length = j := by
    have fits := (List.getElem?_eq_some_iff.mp pos).1
    simp only [List.length_take,j,Nat.min_eq_left (Nat.le_of_lt fits)]
  have afterBegin : q.beginAt + 1 ≤ pre.length + 1 := by rw [preAt,List.length_append,bl]; dsimp [b]; omega
  have noExec := suffix_before_exec (tr := tr) (q := q) (tid := run.tid) afterBegin cut size (by rw [size])
  exact image_facts inv mi archive origin cut birth walk (fun x mem => noFork x (List.mem_append_left _ mem))
    noExec measured growth holds deployment creds

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
