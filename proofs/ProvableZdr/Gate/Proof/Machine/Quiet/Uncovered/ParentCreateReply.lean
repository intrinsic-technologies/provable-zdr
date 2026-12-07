import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateReturn
import ProvableZdr.Gate.Proof.ReplyResult


namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Census.Prov Sub.Pid1FdSources Sub.Kept

/-- Every accepted completion inside the creating wrapper returns through its RET.
The saved syscall row determines the three open arguments even across a schedule. -/
theorem reply {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (pid : c.tid = pid1)
    (called : (Edge.mk s d u es).call = some c)
    (site : ∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
      (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4003c6) :
    Control.selected u ∧ u.RIP = 0x4003c8 ∧ es = [] ∧ c.nr = 2 ∧ c.args.arg2 = 0x800c1 ∧
      c.result = some (u.regValue .rax).toInt ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  rcases Contracts.Attempt.call_cases called with ⟨ans,decision,_⟩ | ⟨ans,decision⟩
  · change d = .reply ans at decision
    subst d
    have saved := Contracts.Attempt.call_reply rfl called
    rw [pid] at saved
    obtain ⟨ref,pending,number,args,result⟩ := saved
    obtain ⟨_,found,ph⟩ := pendingSyscall_lookup ref
    have ip := site _ _ found (.inl ph)
    have mem := (complete_row src.machine found (.inl ph) 0).1
    rw [ip] at mem
    have nr := row_number mem (m := 2) (by decide +kernel)
    have tab := Pid1Prov.savedTable_of_parent inv src.extra.transfers src.prefixMachine
      ⟨ref.task,found,.inl ph⟩ (by rw [ip]; decide +kernel)
    obtain ⟨name,flags⟩ := openArgs_at (p := 0x4070ef) (f := 0x800c1) tab ip (by decide +kernel)
    have atRet : ref.entry.returnPoint.rip = 0x4003c8 := by
      have eq : ref.entry.returnPoint.rip - 2 = 0x4003c6 := BitVec.eq_of_toNat_eq ip
      exact (BitVec.sub_add_cancel _ _).symm.trans (congrArg (· + 2) eq)
    obtain ⟨r,ran,done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step called pid
    have n2 := number.trans nr
    rw [n2] at ran
    obtain ⟨tasks,_,value,out⟩ := Files.open_dispatch_tables ran
    have n : Engine.syscallNumber ref.entry.context = 2 := BitVec.eq_of_toNat_eq nr
    obtain ⟨q,resumed,_⟩ := returning_reply_state pending (inv.endpoint.pid1Process.seccomp ref)
      (by rw [n,←args]; exact ran) out (fun t seen => by
        have before : s.external.task? pid1 = some t := by simpa only [KernelData.task?,tasks] using seen
        exact ⟨inv.endpoint.pid1Quiet.not_pending before,(src.machine.pid1.settled t before).notify⟩) step
    obtain ⟨_,qFound,qPh⟩ := pendingSyscall_lookup q
    have common : q.task = ref.task := Option.some.inj ((by simpa only [KernelData.task?,tasks] using qFound :
      s.external.task? pid1 = some q.task).symm.trans found)
    have eq : q.entry = ref.entry := Task.Phase.syscall.inj (qPh.symm.trans (common ▸ ph))
    have on : Control.selected u := resumed ▸
      ⟨q.selected,by simp [Engine.resumeSyscall,task?_setTask,Task.Phase.isUser]⟩
    have pc : u.RIP = 0x4003c8 := by
      rw [resumed]
      change (q.entry.complete value).RIP = _
      rw [Census.syscallComplete_rip,eq,atRet]
    have got : c.result = some (u.regValue .rax).toInt := by
      change c.result = (Contracts.Attempt.callValue u pid1).map BitVec.toInt at result
      rw [resumed,Contracts.Attempt.callValue_resumed] at result
      rw [resumed]
      change c.result = some ((q.entry.complete value).get .rax).toInt
      rw [complete_rax]
      exact result
    exact ⟨on,pc,Contracts.Reply.open_reply_events inv ran done_,n2,args ▸ BitVec.eq_of_toNat_eq flags,
      got,Cleanup.OpenLog.open_reply_nsm inv step called pid n2⟩
  · change d = .resume c.tid ans at decision
    subst d
    obtain ⟨_,task,entry,wait,found,blocked,number,_⟩ := Contracts.Attempt.call_resume rfl called
    rw [pid] at found
    have ip := site _ _ found (.inr (.inl ⟨wait,blocked⟩))
    have mem := (complete_row src.machine found (.inr (.inl ⟨wait,blocked⟩)) 0).1
    rw [ip] at mem
    exact (src.extra.stop.pid1_open_not_blocked found blocked (row_number mem (m := 2) (by decide +kernel))).elim

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
