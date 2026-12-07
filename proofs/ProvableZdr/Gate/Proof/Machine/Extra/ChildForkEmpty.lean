import ProvableZdr.Gate.Proof.Machine.ForkHistory
import ProvableZdr.Gate.Proof.Machine.Extra.ForkClear
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.Attempt.Wait

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Contracts.Reply

private theorem index_with_saved {e : Edge} {entry : SyscallEntry}
    (saved : SavedEntry e.after entry)
    (old : Option Tid) : childAfter old e = old := by
  cases seen : e.call with
  | none => simp [childAfter,seen]
  | some c =>
    by_cases who : c.tid = pid1
    · have empty : Contracts.Attempt.callValue e.after c.tid = none := by
        rw [who]
        obtain ⟨t,hit,phase | ⟨wait,phase⟩⟩ := saved <;> simp [Contracts.Attempt.callValue,hit,phase]
      have result : c.result = none := by
        rcases Contracts.Attempt.call_cases seen with ⟨a,reply,_⟩ | ⟨a,resume⟩
        · obtain ⟨_,_,_,_,r⟩ := Contracts.Attempt.call_reply reply seen
          simpa [empty] using r
        · obtain ⟨_,_,_,_,_,_,_,_,r⟩ := Contracts.Attempt.call_resume resume seen
          simpa [empty] using r
      simp [childAfter,seen,who,result]
    · simp [childAfter,seen,who]

/-- The monitor's child index is empty at a pending PID-1 fork. The recorded
issue comes from the fork prelude, and every later edge still carries the same
saved entry, so none of its observations can supply a successful parent return. -/
theorem empty_at_pending_fork {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    (call : KernelData.PendingSyscall s.external pid1) (number : Engine.syscallNumber call.entry.context = 57) :
    outstandingChild h = none := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨pre,e,tail,span⟩ := entry_interval (entry := call.entry) inv.reached ⟨_,found,.inl phase⟩
  have cut := span.split
  obtain ⟨v,old⟩ := inv.prefix pre.length e (by simp [cut])
  have before : Invariant installed pre e.before v := by simpa [cut] using old
  obtain ⟨issue,record,retAt⟩ := span.issuedSaved before (machines e (by simp [cut]))
  obtain ⟨i,d,active,atPC⟩ := parentInstruction_source record
  obtain ⟨addr,ret,checked,_,_⟩ := mi.pid1Ctx.pending found phase
  have num : (Engine.syscallNumber call.entry.context).toNat = 57 := by rw [number]; rfl
  have forkPC : addr = 0x400214 := (privconst% ProvableZdr.Gate.Proof.Machine.ForkHistory
    ProvableZdr.Gate.Proof.ForkHistory.syscall_row_57) (num ▸ checked.row)
  have pc : e.before.RIP = 0x400214 := atPC.trans
    ((privconst% ProvableZdr.Gate.Proof.Machine.ForkHistory ProvableZdr.Gate.Proof.ForkHistory.bitvec_add2_inj)
      (retAt.symm.trans ret) |>.trans forkPC)
  have earlier : PriorTransfers pre := fun {front f rest} split =>
    past (pre := front) (post := rest ++ e :: tail) (by simp [cut,split])
  have empty : outstandingChild pre = none :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ForkClear ProvableZdr.Gate.Proof.Extra.noChildInPrelude)
      before earlier (fun f mem => machines f (cut ▸ List.mem_append_left _ mem)) (pc := 0x400214) (by decide)
      ⟨_,Control.activeContext active.1 active.2,pc⟩
  have base : outstandingChild (pre ++ [e]) = none := by
    have quiet : e.call = none := by obtain ⟨a,dec,b,ev⟩ := e; cases d; rfl
    simp only [outstandingChild_snoc,childAfter,quiet,empty]
  have rest (xs : List Edge) (entries : ∀ x ∈ xs, SavedEntry x.after call.entry) (prev : Option Tid) : xs.foldl childAfter prev = prev := by
    induction xs generalizing prev with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,index_with_saved (entries x List.mem_cons_self),ih (fun y mem => entries y (List.mem_cons_of_mem _ mem))]
  have same : outstandingChild ((pre ++ [e]) ++ tail) = outstandingChild (pre ++ [e]) := by
    rw [outstandingChild,List.foldl_append]
    exact rest tail (fun x mem => (span.continuous x mem).2) _
  simpa [cut,List.append_assoc] using same.trans base

end ProvableZdr.Gate.Proof.Extra.ChildTrack
