import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Archive
import ProvableZdr.Gate.Proof.FaithfulFacts
import ProvableZdr.Gate.Proof.Engine

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser Contracts.Attempt

/-- An edge without a PID 1 call changes neither the attempt rows nor the active index.
Device output and the NSM log are the only other inputs of the observer. -/
theorem childEdgeKeepsRows {h : List Edge} {e : Edge} (child : ∀ c, e.call = some c → c.tid ≠ pid1)
    (out : e.events.filterMap installed.vsock.output = [])
    (requests : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts ∧
    (monAt installed (h ++ [e])).active = (monAt installed h).active := by
  have ns := nsm_silent requests
  generalize old : monAt installed h = m
  have keep : (observe installed m e).attempts = m.attempts ∧ (observe installed m e).active = m.active := by
    unfold observe
    rw [out,ns]
    cases call : e.call with
    | none => exact ⟨rfl,rfl⟩
    | some c =>
      simp [child c call,Id.run,bind,pure,forIn]
      repeat' first | split | constructor | rfl
  simpa only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil] using (old ▸ keep)

private theorem dropWhile_all {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true) → l.dropWhile p = []
  | [], _ => rfl
  | x :: xs, all => by
    have head := all x List.mem_cons_self
    simp only [List.dropWhile_cons,head,ite_true]
    exact dropWhile_all fun y member => all y (List.mem_cons_of_mem _ member)

/-- The observer row of an uncut window whose last edge is its first exec. The run starts at
that edge's successor and has selected no decision yet. -/
theorem projectionAtFirstExec {a b : Trace} {q : Attempt} {tid : Tid} {e : Edge} {source sink : PipeId}
    (child : q.child = some tid) (input : q.pipes[0]? = some source) (output : q.pipes[1]? = some sink)
    (span : attemptEdges b q = attemptEdges a q ++ [e])
    (first : ∀ x ∈ attemptEdges a q, executed x tid = false) (hit : executed e tid = true)
    (uncut : deadlinePrefix tid (attemptEdges b q) = none) :
    childProjection b q = some ⟨tid,source,sink,some e.after,[]⟩ := by
  have skipped : (attemptEdges a q).dropWhile (fun x => !executed x tid) = [] :=
    dropWhile_all fun x member => by simp [first x member]
  rw [span] at uncut
  simp only [childProjection,child,input,output,span,uncut,Option.bind_eq_bind,Option.bind_some,
    Option.getD_none,List.dropWhile_append,skipped]
  simp [hit]

end ProvableZdr.Gate.Proof.Extra.EngineReplay
