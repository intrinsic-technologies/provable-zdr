import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolAttempts

/-! The monitor edits only the active attempt. Every other attempt has a closed edge window. -/
namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch

/-- The four refinement fields for a single attempt in the extended trace. -/
structure RowFacts (tr : Trace) (q : Attempt) : Prop where
  reader : ∀ sink, q.pipes[1]? = some sink → ∃ r, OutputReader tr q sink r
  drain : ∀ run, childProjection tr q = some run → ∃ r, AttemptDrain tr q run r
  before : q.drained = true → ∀ run, childProjection tr q = some run →
    ∃ r, OutputReader tr q run.sink r ∧ ∀ z, beforeChild tr q run.tid z →
      z.actor = some pid1 → BeforeWait z run.sink r
  processes : AttemptProcesses (attemptEdges tr q) q

theorem attempts_of_edit {h s w e i q f} (inv : Invariant installed h s w) (active : Active h i q)
    (arr : (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts.modify i f)
    (focus : RowFacts (history (h ++ [e])) (f q)) :
    AttemptRefinement installed (history (h ++ [e])) := by
  have sw := ReadParts.strictWindow_of_invariant inv
  have old := inv.endpoint.refined.attempts
  have casesAt {j : Nat} {x : Attempt} (found : (monitor installed (history (h ++ [e]))).attempts[j]? = some x) :
      ((monAt installed h).attempts[j]? = some x ∧
        attemptEdges (history (h ++ [e])) x = attemptEdges (history h) x) ∨ x = f q := by
    change (monAt installed (h ++ [e])).attempts[j]? = some x at found
    rw [arr,Array.getElem?_modify] at found
    split at found
    · rename_i same
      subst j
      rw [active.2] at found
      exact .inr (Option.some.inj found).symm
    · rename_i diff
      left
      refine ⟨found,?_⟩
      cases finish : x.finishAt with
      | some index => exact ReadParts.attemptEdges_snoc_finished finish ((sw.lt j x found).2 index finish)
      | none =>
        have hit := (sw.win.open_iff j x found).mp finish
        have same := Option.some.inj (active.1.symm.trans hit)
        exact (diff (by simp_all)).elim
  constructor
  · intro j x found p atP
    rcases casesAt found with ⟨prior,stable⟩ | rfl
    · obtain ⟨r,born⟩ := old.reader j x prior p atP
      exact ⟨r,⟨by simpa only [stable] using born.birth⟩⟩
    · exact focus.reader p atP
  · intro j x found run proj
    rcases casesAt found with ⟨prior,stable⟩ | rfl
    · obtain ⟨r,d⟩ := old.drain j x prior run (by simpa only [childProjection,stable] using proj)
      exact ⟨r,⟨by simpa only [stable] using d.origin.birth⟩,
        by simpa only [stable] using d.resumedRead, by simpa only [drainReads,stable] using d.readsAfterWait,
        by simpa only [drainReads,stable] using d.chain, by simpa only [drainReads,stable] using d.output,
        by simpa only [drainReads,stable] using d.eof⟩
    · exact focus.drain run proj
  · intro j x found drained run proj
    rcases casesAt found with ⟨prior,stable⟩ | rfl
    · obtain ⟨r,born,kept⟩ := old.beforeWaitDrained j x prior drained run
        (by simpa only [childProjection,stable] using proj)
      exact ⟨r,⟨by simpa only [stable] using born.birth⟩,by simpa only [beforeChild,stable] using kept⟩
    · exact focus.before drained run proj
  · intro j x found
    rcases casesAt found with ⟨prior,stable⟩ | rfl
    · exact stable ▸ old.processes j x prior
    · exact focus.processes

/-- The active attempt's window contains the newly completed syscall. -/
theorem active_edges {h s w i q e} (inv : Invariant installed h s w) (active : Active h i q) :
    attemptEdges (history (h ++ [e])) q = attemptEdges (history h) q ++ [e] := by
  have sw := ReadParts.strictWindow_of_invariant inv
  have finish := (sw.win.open_iff i q active.2).mpr active.1
  have born := (sw.lt i q active.2).1
  simp only [attemptEdges,finish,Option.getD_none,List.take_of_length_le (Nat.le_succ _)]
  rw [List.drop_append_of_le_length (by omega)]

theorem reader_append {h s w i q e sink} (inv : Invariant installed h s w) (active : Active h i q)
    (atSink : q.pipes[1]? = some sink) :
    ∃ reader, OutputReader (history (h ++ [e])) q sink reader := by
  obtain ⟨r, old⟩ := inv.endpoint.refined.attempts.reader i q active.2 sink atSink
  obtain ⟨p, mem, birth⟩ := old.birth
  exact ⟨r, ⟨p, (active_edges inv active) ▸ List.mem_append_left _ mem, birth⟩⟩

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
