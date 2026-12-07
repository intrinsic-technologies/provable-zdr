import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.PipeBirth
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserProofs Pid1OpenSites

/-- A completed allocation appends its actual identity to the current monitor row. -/
theorem pipeLogPush {h w e c pipe v} (inv : Invariant installed h e.before w)
    (after : Invariant installed (h ++ [e]) e.after v)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (seen : e.call = some c) (pid : c.tid = pid1) (created : createdPipe e c = some pipe) :
    ∃ i q q', Launch.Active h i q ∧ (monAt installed (h ++ [e])).attempts[i]? = some q' ∧
      q'.pipes = q.pipes.push pipe := by
  obtain ⟨a,which,rd,wr,dec,zero,pend,_⟩ := observedPair inv after.machineInv.fds.1 step seen pid created
  cases e with | mk s d u es =>
  change d = .reply a at dec
  subst d
  obtain ⟨_,_,_,_,_,_,_,_,keys,i,q,phase,old,_,_,bad | ⟨_,id,r,row,larger,_⟩⟩ :=
    Proof.Launch.pipe2_reply_step inv inv.machineInv after after.machineInv which.fildes_cases pend step
  · obtain ⟨negative,_⟩ := bad; rw [zero] at negative; contradiction
  obtain ⟨r',row',same | ⟨_,other,p,call,_,_,made,update⟩⟩ :=
    Marker.active_pipes (e := ⟨s,.reply a,u,es⟩) inv after phase old
  · cases Option.some.inj (row.symm.trans row')
    have len := congrArg Array.size (same.symm.trans larger)
    simp at len
  · cases Option.some.inj (seen.symm.trans call)
    cases Option.some.inj (created.symm.trans made)
    exact ⟨i,q,r',⟨(Proof.Launch.monAt_starting_invariants inv.endpoint.monitor phase).2.1,old⟩,row',update⟩

/-- A row present before an edge extends its pipe list or keeps it unchanged. -/
theorem pipeLogStep {pre e s v} {i : Nat} {old : Attempt} (inv : Invariant installed (pre ++ [e]) s v)
    (found : (monAt installed pre).attempts[i]? = some old) :
    ∃ q : Attempt, (monAt installed (pre ++ [e])).attempts[i]? = some q ∧ (old.pipes.toList <+: q.pipes.toList) := by
  have evo := Marker.historyStep inv
  by_cases active : (monAt installed pre).active = some i
  · obtain ⟨q,row,_,_,_,_,_,_,_,_,change⟩ := evo.active_evo i old active found
    refine ⟨q,by simpa [monAt,monitor,List.foldl_append] using row,?_⟩
    rcases change with same | ⟨_,_,_,_,_,_,_,_,push⟩
    · simp [same]
    · rw [push,Array.toList_push]; exact List.prefix_append ..
  · have idx := (Array.getElem?_eq_some_iff.mp found).1
    have eq := evo.inactive_eq i active idx
    exact ⟨old,by simpa [monAt,monitor,List.foldl_append] using eq.trans found,by simp⟩

/-- Slot numbers do not change as additional pipe allocations are recorded. -/
theorem pipeLogPrefix {pre tail s v} {i : Nat} {old : Attempt} (inv : Invariant installed (pre ++ tail) s v)
    (found : (monAt installed pre).attempts[i]? = some old) :
    ∃ q : Attempt, (monAt installed (pre ++ tail)).attempts[i]? = some q ∧ (old.pipes.toList <+: q.pipes.toList) := by
  induction tail generalizing pre old with
  | nil => exact ⟨old,by simpa using found,by simp⟩
  | cons e xs ih =>
    have atE : (pre ++ e :: xs)[pre.length]? = some e := by simp
    obtain ⟨v',after⟩ := ChildReadEnds.invariant_after inv atE
    have inv' : Invariant installed (pre ++ [e]) e.after v' := by simpa [List.take_append,List.take_of_length_le (Nat.le_succ _)] using after
    obtain ⟨middle,atMid,first⟩ := pipeLogStep inv' found
    obtain ⟨q,row,second⟩ := ih (pre := pre ++ [e]) (by simpa using inv) atMid
    exact ⟨q,by simpa using row,first.trans second⟩

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
