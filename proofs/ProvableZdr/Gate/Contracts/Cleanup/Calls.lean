import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser

/-- Recover the source entry of an observed PID 1 syscall, including the
saved entry for an observed resume. The result register is immaterial. -/
private theorem call_entry {s u : KernelState} {d es c}
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) :
    ∃ t entry, s.external.task? pid1 = some t ∧
      (t.phase = .syscall entry ∨ ∃ reason, t.phase = .blocked entry reason) ∧
      (Engine.syscallNumber entry.context).toNat = c.nr ∧ Engine.syscallArguments entry.context = c.args := by
  cases d <;> try contradiction
  case reply answers =>
    cases curr : s.external.current with
    | none => simp [Edge.call,curr] at call
    | some tid =>
      cases pending : s.external.pendingSyscall? tid with
      | none => simp [Edge.call,curr,pending] at call
      | some p =>
        simp only [Edge.call,curr,pending,bind,Option.bind,pure,Option.some.injEq] at call
        subst c
        change tid = pid1 at pid
        subst tid
        refine ⟨p.task,p.entry,Option.get_mem p.present,.inl ?_,rfl,rfl⟩
        have valid := p.pending
        change p.task.phase.syscallEntry?.isSome = true at valid
        cases e : p.task.phase <;> simp [e,Task.Phase.syscallEntry?] at valid
        simp [KernelData.PendingSyscall.entry,e,Task.Phase.syscallEntry?]
  case resume tid answers =>
    cases found : s.external.task? tid with
    | none => simp [Edge.call,found] at call
    | some t =>
      cases phase : t.phase <;> simp only [Edge.call,found,phase,bind,Option.bind,pure,Option.some.injEq] at call <;> try contradiction
      case blocked entry why =>
        subst c
        change tid = pid1 at pid
        subst tid
        exact ⟨t,entry,found,.inr ⟨why,phase⟩,rfl,rfl⟩

/-- The shared kill cut gives the target process record and parent for this exact
observed argument, independently of its return value or which packet resumed it. -/
theorem observed_cleanup_kill {h s w d u es c} (inv : Invariant installed h s w)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 62) :
    ActiveKillTarget installed h s c.args.arg1 ∧ c.args.arg2 = 9 := by
  obtain ⟨t,entry,found,phase,number,args⟩ := call_entry call pid
  simpa only [args] using inv.endpoint.refined.kill.pending t entry found phase (number.trans nr)

/-- Frozen permitted-call check for every PID 1 syscall used in terminal cleanup. -/
theorem cleanup_permitted_call {h s w d u es c} (inv : Invariant installed h s w)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1)
    (number : c.nr ∈ [2,3,34,61,62,230]) : permittedCall installed ⟨s,d,u,es⟩ c := by
  by_cases kill : c.nr = 62
  · obtain ⟨⟨_,_,tid,_,_,_,_,more,_,arg,_,proc,lookup,parent⟩,signal⟩ := observed_cleanup_kill inv call pid kill
    have different : tid ≠ pid1 := by rintro rfl; exact (Nat.lt_irrefl 1 more)
    simp [permittedCall,pid,kill,signal]
    exact ⟨tid,arg,different,proc,lookup,parent⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at number
    rcases number with n | n | n | n | n | n <;> simp [permittedCall,pid,n] at *

end ProvableZdr.Gate.Proof.Cleanup
