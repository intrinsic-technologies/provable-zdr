import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ForkLifetime
import ProvableZdr.Gate.Proof.Sub.MTruncate.WaitGone
import ProvableZdr.Gate.Contracts.Reply.MonitorFinish
import ProvableZdr.Gate.Contracts.Reply.ForkWindow
import ProvableZdr.Gate.Contracts.Attempt.Derive

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch Contracts.Reply

/-- Before the first successful fork of this request every earlier prefix in its window
had an active, childless row, even when a prior request used the same numeric PID. -/
private theorem childlessAt {h i q j x}
    (active : Active h i q) (child : q.child = none)
    (slot : (attemptEdges (history h) q)[j]? = some x) :
    let k := q.beginAt + 1 + j
    Win h i q k ∧ ∃ old, (monK h k).attempts[i]? = some old ∧ old.child = none := by
  have last := last_all h h.length
  rw [monK_all] at last
  have later := noEarlierNext_of (h := h) active.2 (.inr (Nat.le_of_eq (last i active.1).symm))
  have win := win_of_edge active.2 later slot
  obtain ⟨_,plt⟩ := window_active win
  let old := (monK h (q.beginAt + 1 + j)).attempts[i]
  have found : (monK h (q.beginAt + 1 + j)).attempts[i]? = some old := Array.getElem?_eq_getElem plt
  refine ⟨win,old,found,?_⟩
  cases before : old.child with
  | none => rfl
  | some t =>
    obtain ⟨after,atEnd,eq⟩ := child_keep (steps_mono h win.hi) found (by simp [before])
    rw [monK_all] at atEnd
    cases Option.some.inj (atEnd.symm.trans active.2)
    rw [child,before] at eq; contradiction

private theorem noExec {x : Edge} {tid : Tid} (absent : x.before.external.task? tid = none) :
    executed x tid = false := by
  cases x with
  | mk s d u es =>
    cases d <;> simp [executed,absent]

/-- On the new fork edge the child's projection is still absent. There has been
neither a successful exec nor a PID-1 kill in this request's window. -/
theorem forkProjection {h s w i q e c tid} (inv : Invariant installed h s w)
    (active : Active h i q) (child : q.child = none) (other : tid ≠ pid1)
    (source : e.before = s) (seen : e.call = some c) (number : c.nr = 57) :
    childProjection (history (h ++ [e])) {q with child := some tid, parentFailed := false} = none := by
  let r := {q with child := some tid, parentFailed := false}
  have window : attemptEdges (history (h ++ [e])) r = attemptEdges (history h) q ++ [e] :=
    active_edges (q := q) inv active
  have earlier {x} (mem : x ∈ attemptEdges (history h) q) :
      x.before.external.task? tid = none ∧ ∀ c, x.call = some c → c.tid = pid1 → c.nr ≠ 62 := by
    obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨win,old,found,clear⟩ := childlessAt active child slot
    have atX := (pos_of slot).2
    obtain ⟨v,prior⟩ := inv.prefix _ x atX
    have off : outstandingChild (h.take (q.beginAt + 1 + j)) = none := by
      rw [Proof.Launch.outstandingChild_eq_active installed _ prior.endpoint.monitor]
      have on := (window_active win).1
      change (monAt installed _).active = some i at on
      change (monAt installed _).attempts[i]? = some old at found
      simp [Proof.Launch.activeChild,on,found,clear]
    constructor
    · exact MTruncate.alone_task (off ▸ prior.endpoint.refined.lifetime.domain) other
    · intro c call who nr
      obtain ⟨qa,index,_,has,_⟩ := win_kill win inv.endpoint.monitor atX call who nr
      cases Option.some.inj (index.symm.trans found)
      simp [clear] at has
  have prior : outstandingChild h = none := by
    rw [Proof.Launch.outstandingChild_eq_active installed h inv.endpoint.monitor]
    simp [Proof.Launch.activeChild,active.1,active.2,child]
  have finalAbsent : e.before.external.task? tid = none := by
    rw [source]; exact MTruncate.alone_task (prior ▸ inv.endpoint.refined.lifetime.domain) other
  have noExecs : ∀ x ∈ attemptEdges (history (h ++ [e])) r, executed x tid = false := by
    rw [window]
    intro x mem
    rcases List.mem_append.mp mem with old | last
    · exact noExec (earlier old).1
    · obtain rfl := List.mem_singleton.mp last
      exact noExec finalAbsent
  have cut : deadlinePrefix tid (attemptEdges (history (h ++ [e])) r) = none := by
    cases eq : deadlinePrefix tid (attemptEdges (history (h ++ [e])) r) with
    | none => rfl
    | some pre =>
      obtain ⟨x,mem,send⟩ := Contracts.Attempt.deadlinePrefix_killCall (by rw [eq]; rfl)
      rw [Contracts.Attempt.killCall_def] at send
      cases atCall : x.call with
      | none => simp [atCall] at send
      | some c' =>
        simp only [atCall,Option.any_some,Bool.and_eq_true,beq_iff_eq] at send
        obtain ⟨⟨⟨⟨who,nr⟩,_⟩,_⟩,_⟩ := send
        rw [window] at mem
        rcases List.mem_append.mp mem with old | last
        · exact ((earlier old).2 _ atCall who nr).elim
        · obtain rfl := List.mem_singleton.mp last
          cases Option.some.inj (seen.symm.trans atCall)
          omega
  have skipped : (attemptEdges (history (h ++ [e])) r).dropWhile (fun x => !executed x tid) = [] := by
    generalize he : attemptEdges (history (h ++ [e])) r = xs at noExecs ⊢
    clear he
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.dropWhile_cons_of_pos (by simp [noExecs x List.mem_cons_self])]
      exact ih fun y member => noExecs y (List.mem_cons_of_mem _ member)
  change childProjection _ r = none
  unfold childProjection
  rw [show r.child = some tid from rfl]
  cases r.pipes[0]? <;> cases r.pipes[1]? <;> simp [cut,skipped,guard]

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
