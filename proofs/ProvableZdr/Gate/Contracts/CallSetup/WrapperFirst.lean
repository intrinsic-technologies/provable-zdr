import ProvableZdr.Gate.Contracts.CallSetup.WrapperSolo
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CryptoBridge X86Proofs X86.UserProcess

private theorem first_on_path (test : Edge → Prop) {s body t} (path : DispatcherPath s body t) :
    (∀ e ∈ body, ¬test e) ∨ ∃ before e after, body = before ++ e :: after ∧
      (∀ x ∈ before, ¬test x) ∧ test e ∧ DispatcherPath s before e.before ∧
      Engine.step P e.before e.decision = .next e.after e.events ∧ DispatcherPath e.after after t := by
  induction path with
  | nil => exact .inl (by simp)
  | @cons s d u es tail t step allow rest ih =>
    let edge : Edge := ⟨s,d,u,es⟩
    by_cases matchNow : test edge
    · exact .inr ⟨[],edge,tail,rfl,by simp,matchNow,.nil,step,rest⟩
    rcases ih with absent | ⟨before,e,after,eq,old,yes,prior,ran,later⟩
    · exact .inl (by intro f mem; rcases List.mem_cons.mp mem with rfl | other; exact matchNow; exact absent _ other)
    · refine .inr ⟨edge :: before,e,after,by simp [edge,eq],?_,yes,.cons step allow prior,ran,later⟩
      intro f mem
      rcases List.mem_cons.mp mem with rfl | other
      · exact matchNow
      · exact old _ other

/-- Locate the first actual reply between a pending PID-1 syscall and any
later selected parent state. The kernel may block on that first reply. -/
theorem first_pending_reply {s body t task entry} (path : DispatcherPath s body t)
    (current : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) (user : Control.selected t) :
    ∃ delay reply rest answers, body = delay ++ reply :: rest ∧
      (∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) ∧ reply.decision = .reply answers ∧
      reply.before.external.current = some pid1 ∧ reply.before.external.task? pid1 = some task ∧
      (∀ f, SlotSaved s f → SlotSaved reply.before f) ∧
      Engine.step P reply.before (.reply answers) = .next reply.after reply.events ∧ DispatcherPath reply.after rest t := by
  let test (e : Edge) := ∃ a, e.decision = .reply a
  rcases first_on_path test path with no | ⟨delay,reply,rest,split,first,⟨answers,decision⟩,prefixPath,run,suffixPath⟩
  · have same := (pending_before_reply path current found phase (fun e mem a eq => no e mem ⟨a,eq⟩)).2.1
    have «ends» := user.2
    simp [same,phase,Task.Phase.isUser] at «ends»
  · have early := fun e mem a eq => first e mem (Exists.intro a eq)
    obtain ⟨cur,lookup,saved⟩ := pending_before_reply prefixPath current found phase early
    exact ⟨delay,reply,rest,answers,split,early,decision,cur,lookup,saved,decision ▸ run,suffixPath⟩

/-- The first recorded issue and first reply within one wrapper invocation,
with the same pending entry and saved word at issue and first reply. -/
def FirstWrapperReply (p : SyscallPrelude) (f : CallFrame) (body : List Edge) (t : KernelState) : Prop :=
    ∃ setup issue delay reply rest answers task entry,
      body = setup ++ issue :: delay ++ reply :: rest ∧ (∀ e ∈ setup, parentInstruction e ≠ some p.issue) ∧
      parentInstruction issue = some p.issue ∧ issue.after.external.current = some pid1 ∧
      issue.after.external.task? pid1 = some task ∧ SlotSaved issue.after f ∧ (∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) ∧
      reply.decision = .reply answers ∧ reply.before.external.current = some pid1 ∧
      reply.before.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      entry.context.get .rsp = f.slot ∧ Engine.syscallNumber entry.context = p.number ∧
      entry.returnPoint.rip = p.issue + 2 ∧ SlotSaved reply.before f ∧
      Engine.step P reply.before (.reply answers) = .next reply.after reply.events ∧ DispatcherPath reply.after rest t

/-- Recover the wrapper's first issue and first reply before a reached
selected PC outside its prelude. The only historical premise is the actual
singleton CALL, with the measured entry and the bounds for its saved word. -/
theorem wrapper_first_issue_reply (p : SyscallPrelude) {pre s i u body t w}
    (inv : Invariant installed (pre ++ ⟨s,.run i,u,[]⟩ :: body) t w)
    (solo : Solo pid1 s) (call : Ordinary pid1 s i u) (direct : gateCallLength s.RIP.toNat = some 5)
    (target : relativeBranchAt s.RIP.toNat = some p.entry)
    (lo : 0x408000 ≤ (pushAddr s).toNat) (hi : (pushAddr s).toNat + 8 ≤ 0x554728)
    (endUser : Control.selected t) (outside : ¬(t.RIP ∈ p.sites ∨ t.RIP = p.issue)) :
    let f : CallFrame := ⟨⟨s,.run i,u,[]⟩,5⟩
    FirstWrapperReply p f body t := by
  let push : Edge := ⟨s,.run i,u,[]⟩
  let f : CallFrame := ⟨push,5⟩
  have path := (last_segment (e := push) inv.reached).2
  obtain ⟨c,atPush⟩ := inv.prefix pre.length push (by simp [push])
  have mach : Control.MachineControl pre s := by simpa [push] using atPush.endpoint.refined.machine
  obtain ⟨task,look,user⟩ := solo.user
  have sel : Control.selected s := ⟨solo.current,by simp [look,user,Task.Phase.isUser]⟩
  obtain ⟨row,_,pos,_⟩ := gateCallSite_of_length direct
  have tables := (row.push mach sel pos call.step).2.2.1
  have enteredSolo := solo.of_tables tables
  obtain ⟨ut,utLook,utUser⟩ := enteredSolo.user
  have active : Control.selected u := ⟨enteredSolo.current,by simp [utLook,utUser,Task.Phase.isUser]⟩
  have measured := (direct_call_target mach sel direct call.step (target := u.RIP)
    ⟨_,Control.activeContext active.1 active.2,rfl⟩).2.2
  have entered := Option.some.inj (measured.symm.trans target)
  have machines (e : Edge) (mem : e ∈ body) : ∃ h, Control.MachineControl h e.before := by
    obtain ⟨n,pos⟩ := List.getElem?_of_mem (List.mem_append_right pre (List.mem_cons_of_mem push mem))
    obtain ⟨_,src⟩ := inv.prefix n e pos
    exact ⟨_,src.endpoint.refined.machine⟩
  rcases first_on_path (fun e => parentInstruction e = some p.issue) path with no | ⟨setup,issue,after,cut,first,record,_,ran,restPath⟩
  · exact (outside (wrapper_before_issue p path machines enteredSolo (.inl (entered ▸ p.begins)) no).2.1).elim
  · obtain ⟨j,choice,issueUser,atPC⟩ := parentInstruction_source record
    let earlier := pre ++ push :: setup
    have split : pre ++ push :: body = earlier ++ issue :: after := by simp [earlier,cut]
    obtain ⟨v,src⟩ := inv.prefix earlier.length issue (by change (pre ++ push :: body)[earlier.length]? = some issue; rw [split]; simp)
    have atIssue : Invariant installed earlier issue.before v := by rw [split] at src; simpa using src
    have peers := (call_wrapper_peers_of_solo p atIssue solo call direct target first).2
    obtain ⟨actual,entry,cur,found,ph,sp,nr,ret,saved⟩ := call_to_syscall_context p atIssue sel call direct target
      lo hi first (fun e mem => peers e mem _) issueUser atPC (choice ▸ ran)
    obtain ⟨delay,reply,rest,answers,tail,early,decision,owner,look,safe,step,later⟩ := first_pending_reply restPath cur found ph endUser
    exact ⟨setup,issue,delay,reply,rest,answers,actual,entry,by simp [cut,tail],first,record,cur,found,saved,early,decision,
      owner,look,ph,sp,nr,ret,safe f saved,step,later⟩

end ProvableZdr.Gate.Proof.CallSetup
