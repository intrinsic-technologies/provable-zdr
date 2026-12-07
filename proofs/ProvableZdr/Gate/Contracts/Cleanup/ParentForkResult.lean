import ProvableZdr.Gate.Contracts.Launch.ForkParentFrame
import ProvableZdr.Gate.Contracts.Launch.ForkReply
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue
import ProvableZdr.Gate.Proof.Files.Reply

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls X86Proofs

/-- On an accepted parent fork the observed signed return is never zero,
including after a restartable-sequence refresh. This is the value tested
before the only instruction that sets CHILD. -/
theorem parent_fork_observation {h s w u es answers} (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ n : Int, (Edge.mk s (.reply answers) u es).call =
      some ⟨pid1,57,Engine.syscallArguments call.entry.context,some n⟩ ∧
      ((Machine.ThreadContext.capture u).get .rax).toInt = n ∧
      (n < 0 ∨ (1 < n ∧ n < pidMaxLimit)) := by
  obtain ⟨r,v,dispatch,out,bounds,complete⟩ := fork_reply_dispatch inv pending nr step
  have which : catalog.lookup 57 = some (Handler.returning fun _ => Fork.execute) := rfl
  obtain ⟨_,last,_,_,body,_,sweep,eq⟩ := Files.dispatch_return which dispatch
  have kept : (r.kernel.task? pid1).map forkSettled = (s.external.task? pid1).map forkSettled := by
    rw [eq]
    have same := Files.driver_tasks sweep
    exact (show _ = (last.kernel.task? pid1).map forkSettled by simp only [KernelData.task?,same]).trans
      (fork_parent_task call.selected body)
  obtain ⟨user,rax,_,_⟩ := completed_reply_value out
    (fun t got => by
      obtain ⟨t0, found, eq0⟩ := forkSettled_found kept got
      have quiet0 := inv.endpoint.pid1Quiet.not_pending found
      rw [eq0]
      exact quiet0) complete
  refine ⟨v.toInt,?_,congrArg BitVec.toInt rax,bounds⟩
  obtain ⟨task,found,phase⟩ := Option.map_eq_some_iff.mp user
  simp [Edge.call,call.selected,pending,nr,found,phase,rax]

end ProvableZdr.Gate.Proof.Cleanup
