import ProvableZdr.Gate.Proof.Sub.ChildExec.MarkerChildReads
import ProvableZdr.Gate.Proof.Sub.ChildExec.MarkerRecorded
import ProvableZdr.Gate.Proof.Sub.ChildExec.StatusReadMonitor

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser Contracts.Attempt Sub.PhaseWindows

/-- No positive read can consume the status byte before the recorded marker read.
Both reads would have to set the same attempt's marker for the first time. -/
theorem statusReaders : StatusReaders := by
  intro h s w idx q tid id prior fork suffix c inv row emits child pipe cut seen who nr result
  intro early write later cutW first wr file wrote writer kind count opened target one r read bytes
    beforeR atR finish marker set n e beforeN lt found d f m called readNr lookup pipeF res pos
  have parent := markerSpan_read_caller inv row emits child pipe cut seen who nr result early write later cutW
    first wr file wrote writer kind count opened target one r read bytes beforeR atR finish marker set
    n e beforeN lt found d called readNr
  have scalar : d.nr = 0 := by
    rcases readNr with zero | vect
    · exact zero
    · have allowed := ((inv.edges e (List.mem_of_getElem? found)).permitted d called).1
      simp [parent,vect] at allowed
  have valid := inv.endpoint.monitor
  have quiet : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k bound => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt bound)
  obtain ⟨lo,_,_⟩ := (inv.endpoint.refined.attempts.processes idx q row).child tid child
  obtain ⟨base,rest,hist,baseAt,restAt,empty⟩ := KfSigkill.site inv row cut seen who nr result (by omega)
  obtain ⟨_,forkInv⟩ := Contracts.Reply.after_edge inv hist
  have splitH : h = (base ++ prior) ++ fork :: (suffix ++ h.drop (q.finishAt.getD h.length+1)) := restAt ▸ hist
  have distinct := (birth_pipes (tr := history h) forkInv.sourceFacts.extra.childTrack empty valid quiet row cut
    rfl baseAt splitH seen who nr result (by omega) pipe (by simp [cutW]; omega)).2
  obtain ⟨_,_,_,_,activeAt,_,pipesAt⟩ := Launch.attempt_fork_window installed (history h) valid
    quiet row cut seen who nr result (by omega)
  have statusAt (k : Nat) (x : Edge) (start : q.beginAt+1+prior.length+1 ≤ k)
      (bound : k ≤ r) (hit : h[k]? = some x) :
      ∃ v, (monAt installed (h.take k)).active = some idx ∧
        (monAt installed (h.take k)).attempts[idx]? = some v ∧ v.pipes = q.pipes := by
    have inside := in_attempt (q := q) (by omega) (fun f eq => Nat.le_trans bound (finish f eq)) hit
    have len := (List.getElem?_eq_some_iff.mp inside).1
    rw [cut,List.length_append,List.length_cons] at len
    let j := k-(q.beginAt+1+prior.length+1)
    have below : j < suffix.length := by dsimp [j]; omega
    have k1 : q.beginAt+1+(prior.length+1+j) = k := by dsimp [j]; omega
    have k2 : q.beginAt+1+prior.length+1+j = k := by omega
    obtain ⟨active,_⟩ := activeAt (prior.length+1+j) (by omega)
    obtain ⟨v,slot,pipes,_⟩ := pipesAt j (Nat.le_of_lt below)
    exact ⟨v,k1 ▸ active,k2 ▸ slot,pipes⟩
  obtain ⟨vn,an,rn,pn⟩ := statusAt n e (by omega) (by omega) found
  obtain ⟨vr,ar,rr,pr⟩ := statusAt r read (by omega) (by omega) atR
  obtain ⟨_,_,_,⟨_,afterN⟩,_⟩ := Sub.PhaseWindows.edge_facts inv found
  obtain ⟨_,_,_,⟨_,afterR⟩,_⟩ := Sub.PhaseWindows.edge_facts inv atR
  obtain ⟨_,q',after,marked⟩ := parent_status_read called parent scalar lookup pipeF res (by omega)
    afterN.endpoint.monitor an rn (pn ▸ pipe) (pn ▸ distinct)
  obtain ⟨readCall,readFile,atRead,pid,zero,_,held,tgt,returned⟩ := marker
  have unset := (parent_status_read atRead pid zero held tgt (returned_count returned) (Int.natCast_nonneg bytes.size)
    afterR.endpoint.monitor ar rr (pr ▸ pipe) (pr ▸ distinct)).1
  rw [← Contracts.Reply.take_succ_of found] at after
  have bad := marker_persists h (Nat.succ_le_of_lt lt) after rr marked
  rw [unset] at bad
  cases bad

end ProvableZdr.Gate.Proof.Sub.ChildExec
