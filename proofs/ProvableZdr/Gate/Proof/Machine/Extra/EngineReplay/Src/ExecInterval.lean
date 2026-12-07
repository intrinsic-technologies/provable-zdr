import ProvableZdr.Gate.Contracts.Receive.ReadFrameSyscall
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyTaskFrame
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.OutsideFrame
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.AliveCleanup
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ForkSource
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.LimitReturn
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Walk

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Every archived row strictly after the recorded exec belongs to this living incarnation. -/
theorem liveAfterRecordedExec {h j w i q run joint t}
    (inv : Invariant installed h j w) (src : SourceFacts h j)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid)
    (found : j.external.task? run.tid = some t) :
    ∀ {n e}, projectionExecIndex (history h) q run.tid < n → h[n]? = some e →
      outstandingChild (h.take n) = some run.tid ∧ ∃ b, e.before.external.task? run.tid = some b := by
  obtain ⟨k,f,qk,⟨p,birth,_⟩,pos,_,_,_,_,_,_,live⟩ :=
    Sub.ChildAssembly.aliveWindowPrefixWithBirth (suffix := []) (by decide) src (by simpa using inv)
      cur.1 rec.attempt cur.2.1 ⟨_,found⟩
  simp only [List.append_nil] at birth pos live
  obtain ⟨exec,atExec,executed,_⟩ := exec_of_projection rec.projection rec.started
  let jx := projectionExecIndex (history h) q run.tid
  change h[jx]? = some exec at atExec
  obtain ⟨lo,hi⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildExecProjection
    ProvableZdr.Gate.Proof.Extra.ChildTrack.exec_range) rec.projection rec.started
  change q.beginAt + 1 ≤ jx at lo
  have other : run.tid ≠ pid1 := fun same => by
    have gt := birth.2.1; rw [same] at gt; exact Nat.lt_irrefl 1 gt
  obtain ⟨pre,f',tail,_,_,cut,born,alive,_⟩ := src.extra.childTrack.2 run.tid cur.2.1
  have kEq : k = pre.length := by
    obtain ⟨len,_⟩ := List.getElem?_eq_some_iff.mp pos
    rcases Nat.lt_trichotomy k pre.length with lt | same | gt
    · have first : h[pre.length]? = some f' := by rw [cut]; simp
      have future := (live lt first).1
      rw [cut,List.take_left] at future
      cases born.1.symm.trans future
    · exact same
    · let m := k - (pre.length + 1)
      have eq : k = pre.length + 1 + m := by dsimp [m]; omega
      have lim : m ≤ tail.length := by rw [cut] at len; simp only [List.length_append,List.length_cons] at len; omega
      have future := alive m lim
      have atK : h.take k = (pre ++ [f']) ++ tail.take m := by
        rw [cut,eq]; change (pre ++ ([f'] ++ tail)).take _ = _
        rw [← List.append_assoc,show pre.length + 1 = (pre ++ [f']).length by simp,List.take_length_add_append]
      rw [atK] at birth
      cases birth.1.symm.trans future
  obtain ⟨rfl⟩ := kEq
  have quiet := fun n (lt : n < h.length) => Launch.send82Quiet_of_invariant inv n (Nat.le_of_lt lt)
  have open_ := ((Launch.strictWindowInv_monAt installed h quiet).win.open_iff _ _ rec.attempt).mpr cur.1
  let base := h.take (q.beginAt+1)
  let window := attemptEdges (history h) q
  have whole : base ++ window = h := by
    simp only [base,window,attemptEdges,open_,Option.getD_none]
    rw [List.take_of_length_le (l := h) (i := h.length + 1) (by omega)]
    exact List.take_append_drop _ _
  have nonempty : window ≠ [] := by
    obtain ⟨_,mem,_⟩ := exec_mem_of_projection rec.projection rec.started
    exact fun eq => by rw [show attemptEdges (history h) q = [] from eq] at mem; cases mem
  have empty := Launch.attempt_begin_no_child installed (history h) inv.endpoint.monitor quiet rec.attempt nonempty
  change outstandingChild ((h.take (q.finishAt.getD h.length + 1)).take (q.beginAt+1)) = none at empty
  rw [open_,Option.getD_none,List.take_of_length_le (l := h) (i := h.length + 1) (by omega)] at empty
  obtain ⟨prior,preAt,windowAt⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CurrentImage
    ProvableZdr.Gate.Proof.Extra.EngineReplay.fork_after_start') (whole.trans cut) empty alive
  obtain ⟨args,call⟩ := born.2.2.1
  have fails := (Launch.attempt_fork_window installed (history h) inv.endpoint.monitor quiet rec.attempt windowAt
    call rfl rfl rfl (Nat.lt_trans Nat.zero_lt_one born.2.1)).1
  have late : pre.length < jx := by
    rcases Nat.lt_trichotomy jx pre.length with early | eq | later
    · have hit : pre[jx]? = some exec := by simpa only [cut,List.getElem?_append_left early] using atExec
      have enough : base.length ≤ jx := Nat.le_trans (List.length_take_le _ _) lo
      rw [preAt,List.getElem?_append_right enough] at hit
      have archive : h = base ++ prior ++ f' :: tail := by rw [cut,preAt]
      rw [archive] at inv
      have none := MarkerHistory.before_fork inv other empty fails exec (List.mem_of_getElem? hit)
      cases executed.symm.trans none
    · have hit : some f' = some exec := by simpa [eq,cut] using atExec
      cases Option.some.inj hit
      obtain ⟨pc,_,_⟩ := born.2.2.2.1
      have child := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CurrentImage
        ProvableZdr.Gate.Proof.Extra.EngineReplay.current_of_executed') executed
      exact (other (Option.some.inj (child.symm.trans pc.selected))).elim
    · exact later
  intro n e lt loc
  have yes := live (Nat.lt_trans late lt) loc
  exact ⟨yes.1,yes.2.1⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
