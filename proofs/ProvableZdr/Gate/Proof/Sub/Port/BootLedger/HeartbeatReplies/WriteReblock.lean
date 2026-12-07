import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.SendCaller
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.SendWait
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.WaitOrigin

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Walk Extra.KernelStop

/-- Reblocking on the one-byte heartbeat send preserves the complete original iterator. -/
theorem heartbeat_write_reblocked : HeartbeatWaitReblocked 1 := by
  intro h s w answers u es before after entry old wait file _ parts nr one row phase _ shape step found blocked
  obtain ⟨flags,eq⟩ := shape
  simp only [nr,BitVec.reduceEq,ite_false,one] at eq
  subst old
  obtain ⟨g, m, prior, e, old, pre, post, was, previous, _, trace, _⟩ :=
    (KernelFrame.resume parts.machine step).trace
  cases Option.some.inj (was.symm.trans row)
  cases previous.symm.trans phase
  obtain ⟨parent,hit,init,_,_⟩ := parts.machine.pid1.pid1Process.task
  cases Option.some.inj (was.symm.trans hit)
  apply SendCaller.trace (pre.host ▸ parts.machine.pid1.pid1Process.rootNamespace) init _ trace
    (by simpa only [KernelData.task?, post.tasks] using found) blocked
  · intro op chosen
    cases chosen with
    | signal eq => cases eq
    | interrupt eq =>
      cases eq
      exact ⟨SendCaller.resumeSend _ true, SendWait.resume_single rfl rfl true⟩
    | retry eq =>
      cases eq
      exact ⟨SendCaller.resumeSend _ false, SendWait.resume_single rfl rfl false⟩

end ProvableZdr.Gate.Proof.Boot.K2d
