import ProvableZdr.Gate.Proof.Machine.Extra.ChildPostReply
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitFrame
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitSite
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Extra.ChildTrack

/-- A trace record with a signed return value excludes fatal delivery on the return edge. -/
theorem observed_return {s u : KernelState} {tid r es answers c value}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call)
    (frame : ReturnFrame s.external r.kernel) (rawReady : Files.DeliveryReady r.kernel)
    (rawLeaders : Procs.TaskLeaders r.kernel) (out : r.outcome = .returns value)
    (done_ : Engine.completeSyscall P s tid r = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (zero : c.result = some 0) : value = 0 := by
  obtain ⟨caller,delivered⟩ := returning_delivery out done_
  let ctx := Engine.returnFromSyscall caller.entry value
  let m := Engine.resumeSyscall {s with external := r.kernel} caller ctx
  let t := {caller.task with phase := .user}
  have found : m.external.task? tid = some t := by simp [m,t,Engine.resumeSyscall,task?_setTask]
  obtain ⟨ready,leaders⟩ := resume_ready (s := s) caller ctx rawReady rawLeaders
  obtain ⟨task,h,eq⟩ := frame.row (pendingSyscall_lookup call).2.1
  cases Option.some.inj ((pendingSyscall_lookup caller).2.1.symm.trans h)
  have flag : t.rseqNotify = false := (congrArg ReturnTask.rseqNotify eq).trans
    (mi.childCalls.refresh mi.procs.choose_spec.tasks (pendingSyscall_lookup call).2.1)
  rcases signal_return ready leaders found rfl flag delivered with ⟨last,regs,_⟩ | ⟨after,work,hit,dead,_⟩
  · obtain ⟨after,hit,same⟩ := last.row found
    have user : after.phase = .user := congrArg ReturnTask.phase same
    have ip : (Machine.ThreadContext.capture u).get .rax = value :=
      (congrArg (fun c : Machine.ThreadContext => c.get .rax) regs).trans (Contracts.Attempt.complete_rax _ _)
    simp only [Edge.call,call.selected,pending,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      hit,user,ip,Option.map_some,Option.some.injEq] at seen
    subst c
    exact BitVec.eq_of_toInt_eq (Option.some.inj zero)
  · simp only [Edge.call,call.selected,pending,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      hit,dead,Option.map_none,Option.some.injEq] at seen
    subst c
    cases zero

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
