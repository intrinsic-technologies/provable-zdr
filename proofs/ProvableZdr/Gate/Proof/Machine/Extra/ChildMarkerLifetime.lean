import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerRoute
import ProvableZdr.Gate.Contracts.Launch.MarkerHistory

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- After address-space release an exiting task may remain in the task
table without an executable. Neither it nor an absent task can issue a write. -/
def Outside (s : KernelState) (tid : Tid) : Prop :=
  ∀ task, s.external.task? tid = some task → childExecutable s tid = some 4 ∨ ∃ work, task.phase = .exiting work

/-- The physical child-lifetime facts needed on an edge without another
successful fork. The executable may disappear during exit release. -/
structure ImageStep (e : Edge) (tid : Tid) : Prop where
  outside : (Outside e.before tid ∨ executed e tid = true) → Outside e.after tid
  origin : childExecutable e.after tid = some 4 → childExecutable e.before tid = some 4 ∨ executed e tid = true
  absent : e.before.external.task? tid = none → e.after.external.task? tid = none

theorem birth_gate {pre f tid p} (birth : Birth pre f tid p) (mi : MachineInv f.after) (other : tid ≠ pid1) :
    childExecutable f.after tid ≠ some 4 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,output,_⟩ := birth
  intro engine
  have kind := mi.childFds.engine _ 5 _ other engine output
  rcases kind with «ends» | ⟨_,inline,_⟩
  · simp [ChildStdio] at «ends»
  · rcases inline with bad | bad <;> cases bad

private theorem marked_inside {e : Edge} {tid status}
    (record : Contracts.Attempt.preExecObservation tid status e = some .markerWritten)
    (gate : ¬ MarkerHistory.outsideReporter e.before tid) : ¬ Outside e.before tid := by
  obtain ⟨c,_,call,who,_,_,_,_,_⟩ := ChildPremises.marker_write_call record
  have notImage : childExecutable e.before tid ≠ some 4 := by
    intro image
    apply gate
    intro t hit
    simpa only [childExecutable,hit,Option.bind_some] using image
  cases who
  intro outside
  cases d : e.decision with
  | reply a =>
    obtain ⟨ref,_⟩ := Contracts.Attempt.call_reply d call
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup ref
    obtain ⟨work,exit_⟩ := (outside _ found).resolve_left notImage
    cases phase.symm.trans exit_
  | resume t a =>
    obtain ⟨rfl,task,entry,wait,hit,blocked,_⟩ := Contracts.Attempt.call_resume d call
    obtain ⟨work,exit_⟩ := (outside _ hit).resolve_left notImage
    cases blocked.symm.trans exit_
  | _ => simp [Edge.call,d] at call

/-- A physical peek selects an actual earlier marker write at an edge of the
whole suffix, including when the parent read occurs before its final edge. -/
theorem marker_index {suffix : List Edge} {cut : Nat → KernelState} {tid status byte}
    (fresh : Llama2c.pipeBytes (cut 0) status = [])
    (peek : ∃ upto pipe, upto ≤ suffix.length ∧ (cut upto).external.pipe? status = some pipe ∧ pipe.peek 1 = [byte])
    (writer : ∀ (k : Nat) (e : Edge), suffix[k]? = some e → byte ∉ Llama2c.pipeBytes (cut k) status →
      byte ∈ Llama2c.pipeBytes (cut (k+1)) status → Contracts.Attempt.preExecObservation tid status e = some .markerWritten) :
    ∃ (k : Nat) (e : Edge), suffix[k]? = some e ∧ Contracts.Attempt.preExecObservation tid status e = some .markerWritten := by
  obtain ⟨upto,p,bound,found,read⟩ := peek
  have size := List.length_take_of_le bound (l := suffix)
  have whole {k : Nat} {x : Edge} (ix : (suffix.take upto)[k]? = some x) : suffix[k]? = some x := by
    have lt := (List.getElem?_eq_some_iff.mp ix).1
    rw [size] at lt
    rwa [List.getElem?_take_of_lt lt] at ix
  obtain ⟨k,e,ix,seen,_⟩ := ChildPremises.first_marker_write_of_status_peek (suffix.take upto) cut byte fresh
    (by rw [size]; exact found) read (fun _ _ ix => writer _ _ (whole ix))
  exact ⟨k,e,whole ix,seen⟩

/-- For a marked attempt, the weak outside predicate on physical edges
excludes an exec at or before its marker. The walk from the concrete write
excludes all later execs. With image origin and no task re-creation this
gives the strict outside predicate required by the frozen contract. -/
theorem marked_outside_step {front suffix rest : List Edge} {fork : Edge} {last w tid status}
    (inv : Invariant installed (front ++ fork :: (suffix ++ rest)) last w)
    (track : ∀ {h s v}, Invariant installed h s v → ChildTrack rules h s)
    (machine : ∀ {h s v}, Invariant installed h s v → MachineInv s) (other : tid ≠ pid1)
    (noFork : ∀ x ∈ suffix, ∀ c n, x.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (start : childExecutable fork.after tid ≠ some 4) (frames : ∀ e ∈ suffix, ImageStep e tid)
    (inside : ∀ (k : Nat) (x : Edge), suffix[k]? = some x → Contracts.Attempt.preExecObservation tid status x = some .markerWritten →
      ¬ MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix k) tid)
    (marked : ∃ (k : Nat) (x : Edge), suffix[k]? = some x ∧ Contracts.Attempt.preExecObservation tid status x = some .markerWritten) :
    ∀ (i : Nat) (e : Edge), suffix[i]? = some e → (MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix i) tid ∨ executed e tid = true) →
      MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix (i+1)) tid := by
  let cut := MarkerHistory.stateAt fork.after suffix
  have align {k : Nat} {e : Edge} (ix : suffix[k]? = some e) : cut k = e.before ∧ cut (k+1) = e.after :=
    MarkerHistory.stateAt_read (CallSetup.last_segment inv.reached).2 ix
  obtain ⟨k,write,ix,record⟩ := marked
  have wk := (List.getElem?_eq_some_iff.mp ix).1
  have pre := List.drop_eq_getElem_cons wk
  rw [(List.getElem?_eq_some_iff.mp ix).2] at pre
  have split : suffix = suffix.take k ++ write :: suffix.drop (k+1) := by rw [←pre,List.take_append_drop]
  have seen := inside k write ix record
  change ¬ MarkerHistory.outsideReporter (cut k) tid at seen
  rw [(align ix).1] at seen
  have writeIn := marked_inside record seen
  have later := marked_suffix_excludes_exec inv track machine other noFork inside split record
  have noExec (i : Nat) (e : Edge) (pos : suffix[i]? = some e) : executed e tid = false := by
    cases hit : executed e tid with
    | false => rfl
    | true =>
      by_cases early : i < k
      · have first : Outside (cut (i+1)) tid := (align pos).2 ▸ (frames e (List.mem_of_getElem? pos)).outside (.inr hit)
        have carry (d : Nat) (lo : i+1 ≤ d) (hi : d ≤ k) : Outside (cut d) tid := by
          induction d with
          | zero => omega
          | succ d ih =>
            by_cases atI : d = i
            · exact atI ▸ first
            · have ok : d < suffix.length := by omega
              have atD := List.getElem?_eq_getElem ok
              rw [(align atD).2]
              apply (frames _ (List.getElem_mem _)).outside
              exact .inl ((align atD).1 ▸ ih (by omega) (by omega))
        exact (writeIn ((align ix).1 ▸ carry k (by omega) (Nat.le_refl _))).elim
      · by_cases same : i = k
        · cases same
          cases Option.some.inj (ix.symm.trans pos)
          simp [Contracts.Attempt.preExecObservation,hit] at record
        · have inTail : e ∈ suffix.drop (k+1) := by
            apply List.mem_of_getElem? (i := i-(k+1))
            rwa [List.getElem?_drop,show k+1+(i-(k+1)) = i by omega]
          cases (later _ inTail).symm.trans hit
  have gate (i : Nat) (bound : i ≤ suffix.length) : childExecutable (cut i) tid ≠ some 4 := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have atI := List.getElem?_eq_getElem (by omega : i < suffix.length)
      rw [(align atI).2]
      intro image
      rcases (frames _ (List.getElem_mem _)).origin image with before | commit
      · exact ih (by omega) ((align atI).1 ▸ before)
      · cases (noExec _ _ atI).symm.trans commit
  intro i e atI prior
  change MarkerHistory.outsideReporter (cut (i+1)) tid
  rw [(align atI).2]
  rcases prior with was | exec
  · have empty : (cut i).external.task? tid = none := by
      cases hit : (cut i).external.task? tid with
      | none => rfl
      | some t =>
        have image := was t hit
        exact (gate i (Nat.le_of_lt (List.getElem?_eq_some_iff.mp atI).1)
          (by simpa only [childExecutable,hit,Option.bind_some] using image)).elim
    have after := (frames _ (List.mem_of_getElem? atI)).absent ((align atI).1 ▸ empty)
    intro t hit
    cases after.symm.trans hit
  · cases (noExec _ _ atI).symm.trans exec

end ProvableZdr.Gate.Proof.Extra.ChildTrack
