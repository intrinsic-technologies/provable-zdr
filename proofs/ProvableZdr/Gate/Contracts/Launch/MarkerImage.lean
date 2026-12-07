import ProvableZdr.Gate.Contracts.Launch.MarkerControl
import ProvableZdr.Gate.Contracts.Reply.EdgeCut
import ProvableZdr.Gate.Contracts.Attempt.Wait

namespace ProvableZdr.Gate.Proof.MarkerHistory
open Spec Spec.Gate LinuxUser

/-- Either observed syscall form identifies a real task in its pre-state. -/
private theorem call_task {e : Edge} {c : Call} (seen : e.call = some c) :
    ∃ t, e.before.external.task? c.tid = some t := by
  cases dec : e.decision with
  | reply answers =>
    obtain ⟨ref,_⟩ := Contracts.Attempt.call_reply dec seen
    exact ⟨_,(Contracts.Attempt.ref_task ref).1⟩
  | resume tid answers =>
    obtain ⟨who,t,_,_,found,_⟩ := Contracts.Attempt.call_resume dec seen
    exact ⟨t,who ▸ found⟩
  | _ => simp [Edge.call,dec] at seen

/-- On a child status write the monitor selects fd provenance according to
the executable in this task's own space. An engine writer would have to
target this attempt's stdout pipe. -/
theorem reporter_image {e : Edge} {tid status} {a : Monitor} {q : Spec.Gate.Attempt}
    (other : tid ≠ pid1) (record : Contracts.Attempt.preExecObservation tid status e = some .markerWritten)
    (active : a.active.bind (a.attempts[·]?) = some q)
    (separate : q.pipes[1]? ≠ some status)
    (quiet : e.events.filterMap installed.vsock.output = []) (nsm : installed.nsm.observe e = ([],[]))
    (valid : (observe installed a e).valid = true) : ¬ outsideReporter e.before tid := by
  obtain ⟨c,file,call,who,nr,_,fd,target,_⟩ := ChildPremises.marker_write_call record
  obtain ⟨t,found⟩ := call_task call
  rw [who] at found
  intro outside
  have engine := outside t found
  have reject : ((some status : Option PipeId) == q.pipes[1]?) = false :=
    beq_eq_false_iff_ne.mpr (Ne.symm separate)
  simp [observe,call,fd,who,nr,other,quiet,nsm,active,found,engine,target,reject,
    Id.run,bind,pure,forIn] at valid

private theorem after_writer {prior suffix tail last w i x}
    (inv : Invariant installed (prior ++ (suffix ++ tail)) last w)
    (ix : suffix[i]? = some x) :
    ∃ next, Invariant installed ((prior ++ suffix.take i) ++ [x]) x.after next := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp ix
  have drop := List.drop_eq_getElem_cons lt
  rw [eq] at drop
  have split : prior ++ (suffix ++ tail) = (prior ++ suffix.take i) ++ x :: (suffix.drop (i+1) ++ tail) := by
    rw [List.append_assoc,← List.cons_append,← List.append_assoc (suffix.take i),← drop,List.take_append_drop]
  exact Contracts.Reply.after_edge inv split

/-- Every outbound channel operation is attributed to PID 1. A successful
child syscall therefore has an empty list of observed socket operations. -/
theorem child_channel_quiet {m h e} (valid : (channels (vsockOut m (history (h ++ [e])))).valid = true)
    (child : e.actor ≠ some pid1) : e.events.filterMap m.output = [] := by
  let ops := e.events.filterMap m.output
  have ok : (channels (vsockOut m (history h) ++ ops.map (e.actor,·))).valid = true := by
    simpa [ops,history,vsockOut] using valid
  cases last : ops.reverse with
  | nil =>
    simpa [ops] using congrArg List.reverse last
  | cons op rest =>
    have split : ops = rest.reverse ++ [op] := by simpa using congrArg List.reverse last
    rw [split,List.map_append,← List.append_assoc] at ok
    let base := vsockOut m (history h) ++ rest.reverse.map (e.actor,·)
    change (channels (base ++ [(e.actor,op)])).valid = true at ok
    unfold channels at ok
    rw [List.foldl_append] at ok
    cases op <;> simp [child,bne_iff_ne] at ok

private theorem non_ioctl_replies {e : Edge} {c : Call} (call : e.call = some c) (other : c.tid ≠ pid1) :
    (installed.nsm.observe e).2 = [] := by
  cases dec : e.decision <;>
    simp [installed,nsmAPI,dec,call,other,guard,bind,Option.bind,failure,Alternative.failure] <;>
    split <;> rfl

/-- The child writer cannot be in the engine image if its target is distinct
from the active child's stdout. Monitor validity also forces the active attempt
to exist at the write. -/
theorem reporter_of_channel {h : List Edge} {e : Edge} {tid status}
    (validChannel : (channels (vsockOut installed.vsock (history (h ++ [e])))).valid = true)
    (valid : (observe installed (monAt installed h) e).valid = true)
    (other : tid ≠ pid1) (marked : Contracts.Attempt.preExecObservation tid status e = some .markerWritten)
    (separate : ∀ q, (monAt installed h).active.bind ((monAt installed h).attempts[·]?) = some q →
      q.pipes[1]? ≠ some status) : ¬ outsideReporter e.before tid := by
  obtain ⟨c,file,call,who,nr,_,fd,target,_⟩ := ChildPremises.marker_write_call marked
  have actor : e.actor ≠ some pid1 := by simpa [Contracts.Reply.call_actor call,who] using other
  have quiet := child_channel_quiet validChannel actor
  have noReply := non_ioctl_replies call (who ▸ other)
  cases nsm : installed.nsm.observe e with
  | mk reqs reps =>
    have eq : reps = [] := by simpa [nsm] using noReply
    subst reps
    cases reqs with
    | nil =>
      cases found : (monAt installed h).active.bind ((monAt installed h).attempts[·]?) with
      | some q => exact reporter_image other marked found (separate q found) quiet nsm valid
      | none => simp [observe,call,who,nr,other,quiet,nsm,found,Id.run,bind,pure,forIn] at valid
    | cons req rest =>
      simp [observe,call,who,nr,other,quiet,nsm,Id.run,bind,pure,forIn] at valid

/-- A reached status write takes its channel and monitor evidence from the
post-state archived at that edge. Only the pipe distinction is needed. -/
theorem reporter_at_edge_of_channel {prior suffix tail last w i x tid status}
    (inv : Invariant installed (prior ++ (suffix ++ tail)) last w)
    (ix : suffix[i]? = some x) (other : tid ≠ pid1)
    (record : Contracts.Attempt.preExecObservation tid status x = some .markerWritten)
    (separate : ∀ q, (monAt installed (prior ++ suffix.take i)).active.bind
      ((monAt installed (prior ++ suffix.take i)).attempts[·]?) = some q → q.pipes[1]? ≠ some status) :
    ¬ outsideReporter x.before tid := by
  obtain ⟨_,after⟩ := after_writer inv ix
  apply reporter_of_channel after.endpoint.channels.channel _ other record separate
  simpa only [monAt,monitor,history,List.foldl_append,List.foldl_cons,List.foldl_nil] using after.endpoint.monitor

end ProvableZdr.Gate.Proof.MarkerHistory
