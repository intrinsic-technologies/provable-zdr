import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadPipes

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch

private theorem differentPipe {e : Edge} {c : Call} {file : OpenFile} {id sink : PipeId}
    (call : e.call = some c) (found : e.callFile c = some file) (target : file.target = .pipe id)
    (diff : id ≠ sink) (reader : OpenFileId) : sinkRead? reader sink e = none := by
  have unequal : ((OpenTarget.pipe id) == .pipe sink) = false := by
    change (id == sink) = false
    exact beq_eq_false_iff_ne.mpr diff
  simp [sinkRead?, call, found, target, unequal, guard, bind, Option.bind, pure, failure,
    Alternative.failure]
  split <;> rfl

/-- Reading the status marker leaves the output reader's chain unchanged. -/
theorem markerRow {h s w e c i q n id bs} (inv : Invariant installed h s w)
    (source : e.before = s) (cs : CallStep h e c i q) (nr : c.nr = 0) (read : SinkRead e c q n id bs)
    (marker : q.pipes[2]? = some id) :
    RowFacts (history (h ++ [e])) {q with marker := some bs} := by
  apply RowFacts.kept (q := q) (q' := {q with marker := some bs}) (k := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)
  refine ⟨fun _ => reader_append inv cs.active,?_,?_,processAppend inv cs (by omega)⟩
  · intro run proj
    cases child : q.child with
    | none => simp [childProjection,child] at proj
    | some tid =>
      have win := stableParentWindow inv cs child (readCut inv source cs nr read.waited child _)
      obtain ⟨reader,drain⟩ := inv.endpoint.refined.attempts.drain i q cs.active.2 run (win.1 ▸ proj)
      obtain ⟨file,found,target⟩ := read.file
      have diff := readPipesDistinct inv cs.active child (projectionSink proj) marker
      exact ⟨reader,(privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.drain_more)
        drain (active_edges inv cs.active) (differentPipe cs.call found target diff reader)⟩
  · intro drained run proj
    cases child : q.child with
    | none => simp [childProjection,child] at proj
    | some tid =>
      obtain ⟨eq,same,before⟩ := stableParentWindow inv cs child (readCut inv source cs nr read.waited child _)
      obtain ⟨reader,origin,old⟩ := inv.endpoint.refined.attempts.beforeWaitDrained i q cs.active.2 drained run (eq ▸ proj)
      refine ⟨reader,(privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.reader_more)
        (active_edges inv cs.active) origin,?_⟩
      intro z member actor
      have id := same run proj
      exact old z (id ▸ before z (id ▸ member)) actor

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
