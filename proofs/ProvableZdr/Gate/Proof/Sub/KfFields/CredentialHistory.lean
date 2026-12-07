import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialParent
import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialExec
import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialGroup
import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialStage
import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialSchedule
import ProvableZdr.Gate.Contracts.Launch.ExecHistory
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

private theorem child {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (off : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Kept s.external r.kernel := by
  have census : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers,
      n ∈ [2,3,8,9,10,11,12,16,33,34,41,158,218,228,293,302,318] ∨
      n ∈ [0,1,19,20] ∨ n = 117 ∨ n = 119 ∨ n = 59 ∨ n = 231 := by decide
  rcases census _ (mi.childCalls.pending_number off call) with other | transfer | uid | gid | exec | stop
  · exact ordinary mi call other ran
  · exact io mi call transfer ran
  · exact child_setter call off (.inl (BitVec.eq_of_toNat_eq uid)) ran
  · exact child_setter call off (.inr (BitVec.eq_of_toNat_eq gid)) ran
  · exact execve mi call off (BitVec.eq_of_toNat_eq exec) ran
  · exact exit_group mi call (BitVec.eq_of_toNat_eq stop) ran

/-- PID 1's credentials are `initCred`, whose `PF_NPROC_EXCEEDED` flag is clear. -/
private theorem clear_of_row {k : KernelData}
    (row : (k.task? pid1).map Task.credentials = some Credentials.initCred) :
    ∀ t, k.task? pid1 = some t → t.credentials.processLimitFlag = .clear := by
  intro t found
  rw [found, Option.map_some] at row
  rw [Option.some.inj row]
  rfl

/-- One edge keeps PID 1's credentials. A fork keeps them because PID 1 still holds `initCred`
(`row`): the fork clears the caller's `PF_NPROC_EXCEEDED` flag, which `initCred` has clear. -/
theorem step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (edge : Engine.step P s d = .next u es)
    (row : (s.external.task? pid1).map Task.credentials = some Credentials.initCred) :
    Kept s.external u.external := by
  cases d with
  | run i => exact run (KernelFrame.run mi edge).edits
  | resume tid answers => exact resume mi edge
  | schedule tid => exact schedule mi edge
  | network id ev => exact network mi edge
  | trigger id answers => rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at edge; contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_,facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at edge
    contradiction
  | reply answers =>
    rcases Coverage.reply_cases mi.seccomp edge with ⟨_,_,notify,_⟩ | ⟨tid,cur,branch⟩
    · obtain ⟨_,facts⟩ := mi.procs
      simp [KernelData.notifyParent,facts.noNotification] at notify
    rcases branch with ⟨call,r,pend,ran,completed⟩ | ⟨t,work,r,found,phase,ran,done_⟩ |
      ⟨t,r,found,phase,ran,done_⟩ | ⟨t,ctx,addr,r,found,phase,ran,done_⟩
    · have handled := (KernelFrame.handlerKept mi pend ran).1
      apply Eq.trans (completion handled.2.1 handled.2.2 completed)
      by_cases root : tid = pid1
      · subst tid; exact parent inv mi call (clear_of_row row) ran
      · exact child mi call root ran
    · exact exit mi cur found phase ran done_
    · exact (KernelFrame.noExecPhase mi found phase).elim
    · exact start mi ran done_

/-- The archived machine facts restrict every syscall to the gate census.
This version can be used inside the induction that supplies those facts. -/
theorem of_prefix {h s w} (inv : Invariant installed h s w)
    (archive : ∀ e ∈ h, MachineInv e.before)
    (call : KernelData.PendingSyscall s.external pid1) : call.task.credentials = Credentials.initCred := by
  suffices row : (s.external.task? pid1).map Task.credentials = some Credentials.initCred by
    rw [(pendingSyscall_lookup call).2.1,Option.map_some] at row
    exact Option.some.inj row
  -- `at_pending` with each edge's `step` given the credentials reached so far.
  have edges : ∀ e ∈ h, (e.before.external.task? pid1).map Task.credentials = some Credentials.initCred →
      Kept e.before.external e.after.external := by
    intro edge member row
    obtain ⟨idx,atIdx⟩ := List.getElem?_of_mem member
    obtain ⟨_,prior⟩ := inv.prefix idx edge atIdx
    exact step prior (archive edge member) (reached_edge_step inv.reached member) row
  have reached := inv.reached
  clear call archive inv
  induction reached with
  | boot ok loaded =>
    obtain ⟨t,found,creds⟩ := (Boot.loaded_open_environment loaded).2.2
    simp [found,creds]
  | @snoc h s d u es prev edgeStep ih =>
    have before := ih fun e member => edges e (List.mem_append_left _ member)
    exact (edges ⟨s,d,u,es⟩ (by simp) before).trans before

end ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
