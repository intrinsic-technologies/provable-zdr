import ProvableZdr.Gate.Contracts.Cleanup.TerminalSetup
import ProvableZdr.Gate.Contracts.CallSetup.LiveFrames
import ProvableZdr.Gate.Proof.Files.Reply
import ProvableZdr.Gate.Contracts.Cleanup.Wake
import ProvableZdr.Gate.Contracts.CallSetup.LeafStep
import ProvableZdr.Gate.Proof.WaitReturnDomain

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- Even with a positive PID and zero options, an accepted wait for a
matching zombie can return EFAULT on the status copy. The copy runs after
reaping and accounting, and the gate supplies no rusage pointer. -/
theorem zombie_wait_result {ctx last : Context} {caller : Task} {child : LinuxUser.Process}
    {tid : Tid} {status : ExitStatus} (address : BitVec 64)
    (current : ctx.kernel.currentTask? = some caller) (found : ctx.kernel.process? tid.toProcessId = some child)
    (parent : ctx.kernel.parentProcess? child = some caller.process) (dead : child.exitStatus = some status)
    {out} (ran : (Wait4.resume (.pid tid) address 0).run ctx = .ok (out,last)) :
    out = .returns Errno.EFAULT.result ∨ out = .returns (BitVec.ofNat 64 tid.val) := by
  unfold Wait4.resume at ran
  conv at ran => lhs; arg 1; whnf
  simp [getCurrentTask,current,found,parent,dead,selectChild,
    bind,StateT.bind,StateT.run,pure,StateT.pure,
    get,getThe,MonadStateOf.get,StateT.get,Except.bind,Except.pure] at ran
  repeat' first
    | contradiction
    | (cases ran; first | exact .inl rfl | exact .inr rfl)
    | (split at ran)
    | (simp only [setKernel,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,bind,StateT.bind,StateT.run,Except.bind,pure,StateT.pure,Except.pure] at ran)

end ProvableZdr.Gate.Proof.Cleanup
