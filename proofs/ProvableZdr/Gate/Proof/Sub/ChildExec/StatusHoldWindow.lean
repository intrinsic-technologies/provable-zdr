import ProvableZdr.Gate.Proof.Sub.ChildExec.StatusReadSlot
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildOutcome
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PreparedPair

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Sub.PhaseWindows

/-- The PID-1 pipe2 handler runs during preparation, when the active attempt
has no child. It cannot allocate a pipe on an edge with a recorded child. -/
theorem pipeSlot_before_child {h s w d u es w' i q tid n id}
    (inv : Invariant installed h s w) (post : Invariant installed (h ++ [⟨s,d,u,es⟩]) u w')
    (step : Engine.step P s d = .next u es) (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q) (child : q.child = some tid)
    (after : PipeSlotAt (h ++ [⟨s,d,u,es⟩]) n id) : PipeSlotAt h n id := by
  apply pipeSlot_before_pending inv step _ after
  rintro a rfl call _ num
  obtain ⟨_,which,_,pend,_⟩ := Pid1FdSources.PipeSlots.pending_allocation inv inv.sourceFacts call (BitVec.eq_of_toNat_eq num)
  obtain ⟨_,_,_,_,_,_,_,_,keys,j,_,phase,_⟩ :=
    Launch.pipe2_reply_step inv inv.sourceFacts.machine post post.sourceFacts.machine which.fildes_cases pend step
  obtain ⟨_,act,q',hit,empty,_⟩ := Launch.monAt_starting_invariants inv.endpoint.monitor phase
  cases Option.some.inj (active.symm.trans act)
  cases Option.some.inj (row.symm.trans hit)
  cases empty.symm.trans child

/-- Given a recorded child's status read, trace its PID-1 slot backwards over
the intervening replies. A successful close removes a slot and cannot introduce one. -/
theorem statusHeld : StatusHeld := by
  intro h s w idx q tid id prior fork suffix c inv row emits child pipe cut seen who nr result
  intro early write later cutW first wr file wrote writer kind count opened target one r read bytes
    beforeR atR finish marker set n e beforeN lt found
  have valid := inv.endpoint.monitor
  have quiet : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k bound => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt bound)
  obtain ⟨lo,_,_⟩ := (inv.endpoint.refined.attempts.processes idx q row).child tid child
  obtain ⟨_,_,_,_,activeAt,_,pipesAt⟩ := Launch.attempt_fork_window installed ⟨h,none⟩
    valid quiet row cut seen who nr result (by omega)
  have inside := in_attempt (q := q) (K := r) (by omega) finish atR
  have rbound := (List.getElem?_eq_some_iff.mp inside).1
  rw [cut,List.length_append,List.length_cons] at rbound
  obtain ⟨_,_,⟨_,readInv⟩,_,_⟩ := edge_facts inv atR
  obtain ⟨fd,anchor⟩ := (held_iff_pipeSlot readInv).mp (markerRead_holds_pipe readInv marker)
  have carry (k : Nat) (len : n+1+k ≤ r) :
      PipeSlotAt (h.take (n+1+k)) fd id → PipeSlotAt (h.take (n+1)) fd id := by
    induction k with
    | zero => exact fun v => v
    | succ k ih =>
      intro atEnd
      let x := h[n+1+k]'(by have := (List.getElem?_eq_some_iff.mp atR).1; omega)
      have atX : h[n+1+k]? = some x := List.getElem?_eq_getElem _
      obtain ⟨_,step,⟨_,pre⟩,⟨_,post⟩,_⟩ := edge_facts inv atX
      let j := n+1+k - (q.beginAt+1+prior.length+1)
      have index : q.beginAt+1+prior.length+1+j = n+1+k := by dsimp [j]; omega
      have index' : q.beginAt+1+(prior.length+1+j) = n+1+k := by omega
      have bound : j < suffix.length := by dsimp [j]; omega
      obtain ⟨active,_⟩ := activeAt (prior.length+1+j) (by omega)
      obtain ⟨q',slot,_,owner⟩ := pipesAt j (Nat.le_of_lt bound)
      rw [index'] at active
      rw [index] at slot
      have take : h.take (n+1+k+1) = h.take (n+1+k) ++ [x] := by
        exact List.take_succ_eq_append_getElem (List.getElem?_eq_some_iff.mp atX).1
      rw [show n+1+(k+1) = n+1+k+1 by omega,take] at atEnd
      exact ih (by omega) (pipeSlot_before_child pre post step active slot owner atEnd)
  obtain ⟨_,_,_,⟨_,post⟩,_⟩ := edge_facts inv found
  apply (held_iff_pipeSlot post).mpr
  refine ⟨fd,?_⟩
  have final_ := carry (r-(n+1)) (by omega)
  rw [show n+1+(r-(n+1)) = r by omega] at final_
  have before := final_ anchor
  rwa [List.take_succ_eq_append_getElem (List.getElem?_eq_some_iff.mp found).1,
    (List.getElem?_eq_some_iff.mp found).2] at before

end ProvableZdr.Gate.Proof.Sub.ChildExec
