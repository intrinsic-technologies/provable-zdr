import ProvableZdr.Gate.Contracts.Reply.IssuedWrite
import ProvableZdr.Gate.Contracts.Wire.ClassifiedDecision
import ProvableZdr.Gate.Contracts.Wire.CallUniqueness
import ProvableZdr.Gate.Contracts.Wire.WriteIssueInterval

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup Contracts.Reply LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

private theorem recognized_write_syscall {pre w issued} {e : Edge}
    (source : Invariant installed pre e.before w) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (caller : issued.before.RIP.toNat ∈ ReleasePC.frameWrites)
    (record : parentInstruction e = some writePrelude.issue) : wireSyscallEntry issued e = true := by
  obtain ⟨i,choice,active,ip⟩ := parentInstruction_source record
  obtain ⟨task,_,run⟩ := wire_syscall_entry source active (.inr ip) i
  rw [choice] at step
  have actual := (Step.Result.next.inj (step.symm.trans run)).1
  simp [wireSyscallEntry,choice,active.1,active.2,caller,ip,actual,Syscall.pending,task?_setTask,
    Task.Phase.syscallEntry?]
  rfl

/-- The wrapper cut at the issuing instruction names the same CALL as the
later reservation. All edges following that SYSCALL have a hidden PID 1
until it releases the saved entry, including any socket-credit retries. -/
theorem first_issue_of_saved_write {h s w d u es c pre issued old ch f next b j entry sysPre issue delay}
    (inv : Invariant installed h s w)
    (p : PendingSend installed h ⟨s,d,u,es⟩ c w pre issued old ch f next b j)
    (writes : (siteAt h s).writes) (held : SavedEntry s entry)
    (span : EntryInterval h entry sysPre issue delay)
    (record : parentInstruction issue = some writePrelude.issue) :
    ∃ body, sysPre = pre ++ issued :: body ∧ ∀ x ∈ body, parentInstruction x ≠ some writePrelude.issue := by
  obtain ⟨i,choice,active,ip⟩ := parentInstruction_source record
  obtain ⟨cursor,arch⟩ := inv.prefix sysPre.length issue (by simp [span.split])
  have src : Invariant installed sysPre issue.before cursor := by simpa [span.split] using arch
  have owner : (siteAt sysPre issue.before).writes := span.site_while_saved held ▸ writes
  have hist := nonempty_at_wire_site src (by intro boot; rw [boot] at owner; simp [Site.writes] at owner)
  have inside : issue.before.RIP.toNat ∈ ReleasePC.writeWrapper := ip ▸ (by decide +kernel)
  obtain ⟨otherPre,other,_,_,_,_,_,origin,pc,_⟩ := (src.endpoint.refined.wire hist).writeWrapper active owner inside
  obtain ⟨body,split,user,run,caller,last,quiet,early⟩ := origin
  have original : ∀ x ∈ body, wireSyscallEntry other x = false := early rfl
  have first := recognized_write_syscall src span.step pc record
  have full : LastWireCall h otherPre other installed.vsock := by
    refine ⟨body ++ issue :: delay,by simp [span.split,split],user,run,caller,?_,?_,by simp⟩
    · intro x mem sel acts
      rcases List.mem_append.mp mem with before | after
      · exact last x before sel acts
      rcases List.mem_cons.mp after with rfl | later
      · rw [ip]
        decide +kernel
      obtain ⟨t,lookup,pending | ⟨_,blocked⟩⟩ := (span.continuous x later).1
      · have mode := sel.2
        simp [lookup,pending,Task.Phase.isUser] at mode
      · have mode := sel.2
        simp [lookup,blocked,Task.Phase.isUser] at mode
    · intro x mem
      have pass : ∀ y ∈ body, (!wireSyscallEntry other y) = true := fun y m => by simp [original y m]
      rw [List.takeWhile_append_of_pos pass] at mem
      simpa [first,List.takeWhile_cons] using quiet x (by
        have eq : body.takeWhile (fun e => !wireSyscallEntry other e) = body := by
          simpa using (List.takeWhile_append_of_pos (l₂ := ([] : List Edge)) pass)
        rw [eq]
        simpa [first,List.takeWhile_cons] using mem)
  obtain ⟨rfl,rfl⟩ := last_wire_call_unique p.origin full
  refine ⟨body,split,fun x mem same => ?_⟩
  obtain ⟨a,b,rfl⟩ := List.append_of_mem mem
  let prior := pre ++ issued :: a
  have before : Invariant installed (prior ++ x :: b) issue.before cursor := by simpa [prior,split] using src
  obtain ⟨v,arch⟩ := before.prefix prior.length x (by simp)
  have atX : Invariant installed prior x.before v := by simpa using arch
  have seen := recognized_write_syscall atX (last_segment (e := x) before.reached).1 pc same
  rw [original x (by simp)] at seen
  contradiction

end ProvableZdr.Gate.Contracts.Wire
