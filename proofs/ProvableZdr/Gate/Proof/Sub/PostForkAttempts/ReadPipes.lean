import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalPipes
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadWindow

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch

/-- Recover the tracked child at the fork target, including a fork at the end of the history. -/
private theorem trackAfter {h s w pre f rest} (inv : Invariant installed h s w)
    (split : h = pre ++ f :: rest) : Extra.ChildTrack Extra.ChildTrack.rules (pre ++ [f]) f.after := by
  have path := (CallSetup.last_segment (e := f) (split ▸ inv.reached)).2
  cases rest with
  | nil =>
    have final : s = f.after := by cases path; rfl
    rw [← final,← split]
    exact inv.sourceFacts.extra.childTrack
  | cons x xs =>
    have atX := (inv.sourceFacts.past (show h = (pre ++ [f]) ++ x :: xs by simpa using split)).1
    have same : f.after = x.before := (MarkerHistory.stateAt_read (suffix := [x]) (tail := xs) path (j := 0) (by simp)).1
    exact same ▸ atX.2.childTrack

/-- The active recorded child was forked with distinct output and status pipes. Their
positions in the monitor agree with that fork's recorded channels through collection. -/
theorem readPipeSnapshot {h s w i q tid} (inv : Invariant installed h s w)
    (active : Active h i q) (child : q.child = some tid) :
    ∃ input output status, q.pipes.toList = [input,output,status] ∧
      input ≠ output ∧ status ≠ input ∧ status ≠ output := by
  obtain ⟨lo,_,f,member,c,call,who,nr,result⟩ := (inv.endpoint.refined.attempts.processes i q active.2).child tid child
  obtain ⟨prior,suffix,split⟩ := List.append_of_mem member
  have positive : 0 < tid.val := by omega
  obtain ⟨base,rest,hist,baseAt,restAt,empty⟩ := KfSigkill.site inv active.2 split call who nr result positive
  obtain ⟨p,born⟩ := Extra.ChildTrack.birth_at_fork (trackAfter inv hist) empty call who nr result positive
  obtain ⟨_,_,_,_,⟨q0,on,row,_,in0,out0,st0⟩,_,io,si,so,_⟩ := born
  have valid := inv.endpoint.monitor
  have quiet (k) (lt : k < h.length) := Proof.Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt lt)
  obtain ⟨_,_,_,_,act,_,pipes⟩ := Proof.Launch.attempt_fork_window installed (history h) valid quiet
    active.2 split call who nr result positive
  have cut := KfSigkill.take_after_fork (tr := history h) split rfl baseAt (restAt ▸ hist)
    (k := 0) (Nat.zero_le _)
  simp only [Nat.add_zero,List.take_zero,List.append_nil] at cut
  have idx : (monAt installed ((base ++ prior) ++ [f])).active = some i := by
    cases suffix with
    | cons x xs =>
      have atIdx := (act (prior.length+1) (by simp)).1
      rwa [← Nat.add_assoc,cut] at atIdx
    | nil =>
      have finish := ((ReadParts.strictWindow_of_invariant inv).win.open_iff i q active.2).2 active.1
      have endRest : rest = [] := by simp [restAt,finish]
      have endH : h = (base ++ prior) ++ [f] := by simpa [endRest] using hist
      exact endH ▸ active.1
  have atIdx := on.symm.trans idx
  cases Option.some.inj atIdx
  obtain ⟨q1,found,eq,_⟩ := pipes 0 (Nat.zero_le _)
  simp only [Nat.add_zero,cut] at found
  cases Option.some.inj (row.symm.trans found)
  rw [eq] at in0 out0 st0
  have len := (Proof.Launch.attempt_pipes_birth installed (history h) valid quiet
    active.2 split call who nr result positive st0).1
  refine ⟨p.input,p.output,p.status,?_,io,si,so⟩
  apply List.ext_getElem?
  intro j
  cases j with
  | zero => simpa using in0
  | succ j =>
    cases j with
    | zero => simpa using out0
    | succ j =>
      cases j with
      | zero => simpa using st0
      | succ j =>
        exact List.getElem?_eq_none (by simp [len])

theorem readPipesDistinct {h s w i q tid out status} (inv : Invariant installed h s w)
    (active : Active h i q) (child : q.child = some tid)
    (output : q.pipes[1]? = some out) (marker : q.pipes[2]? = some status) : status ≠ out := by
  obtain ⟨_,o,m,shape,_,_,ne⟩ := readPipeSnapshot inv active child
  rw [← Array.getElem?_toList] at output marker
  rw [shape] at output marker
  exact (Option.some.inj marker) ▸ (Option.some.inj output) ▸ ne

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
