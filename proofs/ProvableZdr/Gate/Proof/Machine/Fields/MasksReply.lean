import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyArch
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyDevices
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyExec
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyExitGroup
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyIO
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyKill

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk

private theorem catalog : ∀ n ∈ gateReplyNumbers,
    n ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318] ∨
    n ∈ [0,1,19,20] ∨ n = 16 ∨ n = 41 ∨ n = 57 ∨ n = 59 ∨ n = 62 ∨ n = 158 ∨ n = 228 ∨ n = 231 := by decide

private theorem parent_kill {h s w answers r tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (p : KernelData.PendingSyscall s.external tid) (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (ran : Syscalls.execute s.external (Engine.syscallNumber p.entry.context) (Engine.syscallArguments p.entry.context)
      answers (Engine.cpuInfo P) = .ok r) : Rows r.kernel := by
  have parent : tid = pid1 := by
    refine Classical.byContradiction (fun child => ?_)
    have listed := mi.childCalls.pending_number child p
    rw [number] at listed
    exact absurd listed (by decide)
  subst tid
  have n : Engine.syscallNumber p.entry.context = 62 := BitVec.eq_of_toNat_eq number
  exact kill_rows inv mi p number (n ▸ ran)

/-- Each permitted non-fork call preserves the mask and the active SIGKILL queue,
both in its handler and through delivery when the engine completes the reply. -/
theorem reply {h s w u es answers c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (seen : (Edge.mk s (.reply answers) u es).call = some c)
    (allowed : permittedCall installed ⟨s,.reply answers,u,es⟩ c) (other : c.nr ≠ 57)
    (step : Engine.step P s (.reply answers) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  obtain ⟨p, pending, nr, args, _⟩ := Contracts.Attempt.call_reply rfl seen
  obtain ⟨r, ran, done_⟩ := Files.reply_dispatch_of_allow (tid := c.tid)
    (fun ref _ => by simp [Engine.seccompVerdict, mi.seccomp c.tid ref.task (Option.get_mem ref.present)])
    step seen rfl
  simp only [nr,args,BitVec.ofNat_toNat] at ran
  obtain ⟨⟨_,next,noRestore⟩,_⟩ := ChildCases.handlerKept inv mi pending ran
  have old := Rows.of_fields mi.masks
  suffices post : Rows r.kernel from (post.scheduled (ScheduleRows.complete next noRestore done_)).fields
  have shape := catalog _ (processHandler_of_permitted allowed)
  rw [nr] at shape
  rcases shape with simple | io | ioctl | socket | fork | exec | kill | arch | clock | group
  · exact simple_rows old mi.sockets simple ran
  · exact IO.transfer_rows old (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.sockets
      (ChildCases.callerTargets mi p) io ran
  · have n : Engine.syscallNumber p.entry.context = 16 := BitVec.eq_of_toNat_eq ioctl
    exact ioctl_rows old (ChildCases.ioctlSite mi p n) (n ▸ ran)
  · have n : Engine.syscallNumber p.entry.context = 41 := BitVec.eq_of_toNat_eq socket
    exact socket_rows old (n ▸ ran)
  · exact (other (nr.trans fork)).elim
  · exact Exec.execve_rows inv mi p (BitVec.eq_of_toNat_eq exec) ran
  · exact parent_kill inv mi p kill ran
  · exact (arch_rows mi p (BitVec.eq_of_toNat_eq arch) ran).1.1
  · have n : Engine.syscallNumber p.entry.context = 228 := BitVec.eq_of_toNat_eq clock
    exact clock_rows old (n ▸ ran)
  · exact exit_group_rows inv mi p (BitVec.eq_of_toNat_eq group) ran

end ProvableZdr.Gate.Proof.MaskSteps
