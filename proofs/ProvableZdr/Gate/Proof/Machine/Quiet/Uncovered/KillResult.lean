import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillSleepReturn
import ProvableZdr.Gate.Contracts.Launch.KillResultCases
import ProvableZdr.Gate.Contracts.Launch.ForkCall
import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialHistory
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Contracts.Attempt CallSetup Sub.Pid1FdSources

private theorem reply_value {h s w u es answers c} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (called : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 62) :
    c.result = some 0 ∨ c.result = some (-3) := by
  have packet := Contracts.Attempt.call_reply rfl called
  rw [who] at packet
  obtain ⟨ref,atCall,num,_,_⟩ := packet
  obtain ⟨cur,found,ph⟩ := pendingSyscall_lookup ref
  have number : Engine.syscallNumber ref.entry.context = 62 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
  obtain ⟨target,sig⟩ := inv.endpoint.refined.kill.pending ref.task ref.entry found (.inl ph) (num.symm.trans nr)
  obtain ⟨_,_,tid,_,_,_,_,lo,hi,arg,group,_⟩ := target
  let raw := Engine.syscallArguments ref.entry.context
  have decoded : (⟨(raw.arg1.setWidth 32).toNat⟩ : Tid) = tid := by simpa only [raw,arg] using setWidth_tid hi
  have idNat : (raw.arg1.setWidth 32).toNat = tid.val := congrArg Tid.val decoded
  have signed := BitVec.toInt_eq_toNat_of_lt (x := raw.arg1.setWidth 32) (by
    change 2 * (raw.arg1.setWidth 32).toNat < 2^32
    change (raw.arg1.setWidth 32).toNat = tid.val at idNat
    change tid.val < 2^22 at hi
    omega)
  obtain ⟨r,dispatch,done_⟩ := reply_exec atCall (src.machine.seccomp _ _ found) step
  have quiet := (Fields.Pid1.replyHandler inv src.machine ref atCall dispatch).1.quiet
  rw [number] at dispatch
  obtain ⟨last,body⟩ := kill_syscall_handler dispatch
  obtain ⟨init,hit,owner,_⟩ := inv.endpoint.pid1Process.task
  cases Option.some.inj (found.symm.trans hit)
  have current : s.external.currentTask? = some ref.task := by
    change s.external.current.bind s.external.task? = some ref.task
    rw [show s.external.current = some pid1 from cur]
    exact found
  have cred := Sub.KfFields.Pid1Credentials.of_prefix inv src.prefixMachine ref
  have cap : ref.task.credentials.capabilities.kill = true := by rw [cred]; decide
  have separate : tid.toProcessId ≠ .namespaceInit := by
    intro eq
    have := congrArg ProcessId.val eq
    change tid.val = 1 at this
    omega
  have result := deadline_kill_outcome raw _ ref.task (by rw [signed,idNat]; exact_mod_cast lo)
    (by rw [signed,idNat]; exact_mod_cast hi)
    (by change ((Engine.syscallArguments ref.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
    current cap (by
      intro other lookup
      rw [decoded,group] at lookup
      cases Option.some.inj lookup
      exact ⟨owner ▸ separate,separate⟩) body
  have returned {v} (out : r.outcome = .returns v) : c.result = some v.toInt := by
    obtain ⟨user,rax,_,_⟩ := Cleanup.completed_reply_value out (fun _ seen => quiet.not_pending seen) done_
    exact Cleanup.observed_completed_result called (who ▸ user) rax
  exact result.imp (fun ret => returned (v := 0) ret) (fun ret => returned (v := Errno.ESRCH.result) ret)

/-- A reached kill-wrapper RET sees one of the two results admitted by the handler. -/
theorem kill_ret_value {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400297) :
    s.regValue .rax = 0 ∨ s.regValue .rax = -3 := by
  obtain ⟨pre,x,_,t,en,v,split,_,found,carry,cap,shown,_⟩ :=
    setter_return inv src sel (by rw [pc]; decide +kernel)
  obtain ⟨_,prior⟩ := inv_at inv split
  have sf := src_at src split
  obtain ⟨c,called,who⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillSleepReturn
    ProvableZdr.Gate.Proof.QuietRest.ParentKill.completed_call) prior sf found carry (step_at inv split) shown
  obtain ⟨t',entry,lookup,carried,num,args,res⟩ := Sub.MTruncate.pid1_record_entry called who
  obtain rfl := Option.some.inj (lookup.symm.trans found)
  obtain rfl := Sub.MTruncate.carries_unique carried carry
  obtain ⟨row,rip⟩ := complete_row sf.machine found carry v
  have endpc : (entry.complete v).RIP.toNat = 0x400297 := cap ▸ pc
  have atpc : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400295 := by omega
  rw [atpc] at row
  have nr : c.nr = 62 := num.trans (row_number row (by decide))
  rw [Sub.MTruncate.scrub_callValue shown] at res
  have values : c.result = some 0 ∨ c.result = some (-3) := by
    rcases Contracts.Attempt.call_cases called with ⟨a,dec,_⟩ | ⟨a,dec⟩
    · obtain ⟨b,d,u,es⟩ := x
      dsimp only at dec
      subst d
      exact reply_value prior sf (step_at inv split) called who nr
    · obtain ⟨_,_,en,wait,hit,blocked,n,_,_⟩ := Contracts.Attempt.call_resume dec called
      have allowed := (Extra.KernelStop.pid1WaitArgs sf.extra.stop (who ▸ hit) blocked).number
      rw [BitVec.eq_of_toNat_eq (n.symm.trans nr) (y := (62 : BitVec 64))] at allowed
      exact (False.elim ((by decide : (62 : BitVec 64) ∉ [0,1,20,34,42,61,230]) allowed))
  rw [res] at values
  exact values.imp (fun h => BitVec.toInt_inj.mp (Option.some.inj h)) (fun h => BitVec.toInt_inj.mp (Option.some.inj h))

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
