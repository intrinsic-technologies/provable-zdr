import ProvableZdr.Gate.Proof.EngineProjection.RunHistory
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyTaskFrame
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitFrame
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.OutsideFrame
import ProvableZdr.Gate.Proof.Sub.KfFields.FileEndArchive

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.ChildTrack Extra.EngineReplay

/-- Transport an invariant from the actual joint exec through the recorded incarnation.
The edge proof receives the source machine, its live engine image and the fork exclusion. -/
theorem engineWindow {h s w i q run joint t} (F : KernelState → Prop)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (found : s.external.task? run.tid = some t) (startImage : Outside joint run.tid)
    (initial : MachineInv joint → F joint)
    (preserve : ∀ {g x v y d es}, Invariant installed g x v → MachineInv x →
      run.tid ≠ pid1 → Engine.step P x d = .next y es →
      (∀ c n, (Edge.mk x d y es).call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) →
      Outside x run.tid → F x → F y) : F s := by
  let n := projectionExecIndex (history h) q run.tid
  obtain ⟨exec,idx,did,jointAt⟩ := exec_of_projection rec.projection rec.started
  have pos : h[n]? = some exec := idx
  obtain ⟨lt,atN⟩ := List.getElem?_eq_some_iff.mp pos
  have split : h = h.take n ++ exec :: h.drop (n+1) := by
    conv => lhs; rw [← List.take_append_drop n h,List.drop_eq_getElem_cons lt,atN]
  have path := (CallSetup.last_segment (split ▸ inv.reached)).2
  have nei := exec_mem_of_projection rec.projection rec.started
  obtain ⟨witness,mem,_⟩ := nei
  have nonempty := List.ne_nil_of_mem mem
  obtain ⟨earlier,tail,_,_,_,window,noEarly,frames,_⟩ := framedAttemptTailWith
    (fun e tid => (Outside e.before tid → Outside e.after tid) ∧ (tid = run.tid → Outside e.before run.tid → F e.before → F e.after))
    (fun old facts off live step nf => ⟨Sub.ExecIsolation.OutsideFrame.outsideKept_of
      Sub.ChildExec.ReplyFrames.replyTaskFrame_closed Sub.ChildExec.ExitFrames.exitFrame old facts off live step,
      fun eq => eq ▸ preserve old facts.machine (eq ▸ off) step nf⟩) inv src rec.attempt cur.1 rec.channels.1 nonempty found
  let base := h.take (q.beginAt+1)
  have quiet := fun k (hk : k < h.length) => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have open_ : q.finishAt = none := ((Launch.strictWindowInv_monAt installed h quiet).win.open_iff _ _ rec.attempt).mpr cur.1
  have whole : h = (base ++ earlier) ++ tail := by
    rw [List.append_assoc,←window]
    simp only [attemptEdges,open_,Option.getD_none]
    rw [List.take_of_length_le (by omega : h.length ≤ h.length + 1)]
    exact (List.take_append_drop _ _).symm
  have lower : base.length ≤ n := by
    dsimp [base,n,projectionExecIndex]
    simp only [List.length_take]
    omega
  have after : (base ++ earlier).length ≤ n := by
    apply Nat.le_of_not_gt
    intro early
    have idx' := pos
    rw [whole,List.getElem?_append_left early,List.getElem?_append_right lower] at idx'
    exact Bool.noConfusion ((noEarly exec (List.mem_of_getElem? idx')).symm.trans did)
  have tailFrame {e : Edge} (member : e ∈ h.drop (n+1)) := by
    rw [whole,List.drop_append, List.drop_eq_nil_iff.mpr (by omega : (base ++ earlier).length ≤ n+1), List.nil_append] at member
    exact frames e (List.mem_of_mem_drop member)
  have follow {x y xs} (trace : CallSetup.DispatcherPath x xs y)
      (held : Outside x run.tid) (old : F x)
      (every : ∀ e ∈ xs, (Outside e.before run.tid → Outside e.after run.tid) ∧ (Outside e.before run.tid → F e.before → F e.after)) : F y := by
    induction trace with
    | nil => exact old
    | cons _ _ _ ih =>
      obtain ⟨frame,next⟩ := every _ List.mem_cons_self
      exact ih (frame held) (next held old) (fun e m => every e (List.mem_cons_of_mem _ m))
  have startMI : MachineInv exec.after := by
    generalize subset : h.drop (n+1) = suffix at path
    cases path with
    | nil => exact src.machine
    | @cons x d y es more z _ _ _ =>
      apply src.prefixMachine ⟨exec.after,d,y,es⟩
      apply List.mem_of_mem_drop (i := n+1)
      rw [subset]
      exact List.mem_cons_self
  exact follow path (jointAt ▸ startImage) (jointAt ▸ initial (jointAt ▸ startMI)) fun e member =>
    ⟨(tailFrame member).1,(tailFrame member).2 rfl⟩

end ProvableZdr.Gate.Proof.EngineProjectionCases
