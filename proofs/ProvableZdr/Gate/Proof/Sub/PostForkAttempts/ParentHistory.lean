import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Rows
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Kept
import ProvableZdr.Gate.Contracts.Attempt.Derive

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch

/-- An edge after the deadline cut, or a parent edge that leaves the cut fixed, retains
both the run and the interleaved parent steps to which the pre-wait frame applies. -/
theorem stableParentWindow {h s w i q e c tid} (inv : Invariant installed h s w)
    (cs : CallStep h e c i q) (child : q.child = some tid)
    (cut : deadlinePrefix tid (attemptEdges (history h) q ++ [e]) =
      deadlinePrefix tid (attemptEdges (history h) q)) :
    childProjection (history (h ++ [e])) q = childProjection (history h) q ∧
    (∀ run, childProjection (history (h ++ [e])) q = some run → run.tid = tid) ∧
    ∀ z, beforeChild (history (h ++ [e])) q tid z → beforeChild (history h) q tid z := by
  have lo := ((inv.endpoint.refined.attempts.processes i q cs.active.2).child tid child).1
  obtain ⟨noExec,parent⟩ := pid1_call_quiet cs.call cs.tid tid lo
  exact (privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.window_child)
    (active_edges inv cs.active) child parent noExec cut

theorem processAppend {h s w i q e c} (inv : Invariant installed h s w)
    (cs : CallStep h e c i q) (nr : c.nr ≠ 57) :
    AttemptProcesses (attemptEdges (history (h ++ [e])) q) q := by
  rw [active_edges inv cs.active]
  apply (privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.processes_snoc)
    (inv.endpoint.refined.attempts.processes i q cs.active.2)
  intro c' seen _
  cases Option.some.inj (seen.symm.trans cs.call); exact nr

theorem ordinaryRow {h s w i q e c} (inv : Invariant installed h s w) (cs : CallStep h e c i q)
    (nr : c.nr ≠ 57) (nonread : c.nr ≠ 0)
    (stable : ∀ tid, q.child = some tid →
      childProjection (history (h ++ [e])) q = childProjection (history h) q ∧
      (∀ run, childProjection (history (h ++ [e])) q = some run → run.tid = tid) ∧
      ∀ z, beforeChild (history (h ++ [e])) q tid z → beforeChild (history h) q tid z) :
    RowFacts (history (h ++ [e])) q := by
  have old := inv.endpoint.refined.attempts
  refine ⟨fun _ => reader_append inv cs.active,?_,?_,processAppend inv cs nr⟩
  · intro run proj
    cases child : q.child with
    | none => simp [childProjection,child] at proj
    | some tid =>
      obtain ⟨reader,drain⟩ := old.drain i q cs.active.2 run ((stable tid child).1 ▸ proj)
      exact ⟨reader,(privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.drain_more)
        drain (active_edges inv cs.active) (sinkRead_none cs.call (.inl nonread) _ _)⟩
  · intro drained run proj
    cases child : q.child with
    | none => simp [childProjection,child] at proj
    | some tid =>
      obtain ⟨eq,same,before⟩ := stable tid child
      obtain ⟨reader,origin,frames⟩ := old.beforeWaitDrained i q cs.active.2 drained run (eq ▸ proj)
      refine ⟨reader,(privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.reader_more)
        (active_edges inv cs.active) origin,?_⟩
      intro z member actor
      have id := same run proj
      exact frames z (id ▸ before z (id ▸ member)) actor

theorem RowFacts.kept {tr q q'} (old : RowFacts tr q) (k : Kept q' q) : RowFacts tr q' := by
  constructor
  · intro sink pos
    obtain ⟨r,origin⟩ := old.reader sink (k.pipes ▸ pos)
    exact ⟨r,k.reader origin⟩
  · intro run proj
    obtain ⟨r,d⟩ := old.drain run (k.projection tr ▸ proj)
    exact ⟨r,k.drain d⟩
  · intro drained run proj
    obtain ⟨r,born,frames⟩ := old.before (k.drained ▸ drained) run (k.projection tr ▸ proj)
    exact ⟨r,k.reader born,fun z member => frames z (k.before.mp member)⟩
  · rw [k.edges tr]; exact k.processes old.processes

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
