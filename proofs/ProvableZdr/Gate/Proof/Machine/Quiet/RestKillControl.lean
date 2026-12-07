import ProvableZdr.Gate.Proof.Machine.Quiet.RestReplyLayout
import ProvableZdr.Gate.Proof.Machine.ProcessKill
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private theorem kill_kept {k u : KernelData} {g tid} (old : VM.NoKvm k)
    (effect : Contracts.Sink.ChildKillEffect k g tid u) :
    u.spaces = k.spaces ∧ u.backing = k.backing ∧ VM.NoKvm u := by
  have wake : let z := (k.wakeForSignal g tid Signal.SIGKILL).1
      z.spaces = k.spaces ∧ z.backing = k.backing ∧ z.openFiles = k.openFiles ∧ z.drivers.kvm = k.drivers.kvm := by
    unfold KernelData.wakeForSignal
    repeat' first | exact ⟨rfl,rfl,rfl,rfl⟩ | dsimp only [Id.run,pure] | split
  cases effect
  · exact ⟨rfl,rfl,old⟩
  all_goals exact ⟨wake.1,wake.2.1,fun id f found => old.files id f (wake.2.2.1 ▸ found),
    -- `KernelData.kvm` is an abbrev for `drivers.kvm`, which `▸` does not match
    show (k.wakeForSignal g tid Signal.SIGKILL).1.kvm.vms.toList = [] by
      rw [show (k.wakeForSignal g tid Signal.SIGKILL).1.kvm = k.kvm from wake.2.2.2]; exact old.vms⟩

/-- Delivery to the recorded child can update signal queues and exit status.
The syscall leaves the gate image and all writable mappings alone. -/
theorem kill_layout {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (seen : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 62) :
    ReturnLayout h ⟨s,d,u,es⟩ := by
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    apply reply_layout_of_handler inv src target step seen pid
    intro r ran
    have obs := Contracts.Attempt.call_reply rfl seen
    rw [pid] at obs
    obtain ⟨ref,_,num,args,_⟩ := obs
    rw [nr,args] at ran
    obtain ⟨last,body,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release
      (body := Kill.execute) rfl ran
    obtain ⟨_,_,effect⟩ := Procs.KillCall.handlerEffect inv ref (BitVec.eq_of_toNat_eq (num.symm.trans nr)) body
    obtain ⟨spaces,store,free⟩ := kill_kept inv.endpoint.noKvm effect
    rw [release free]
    exact ⟨spaces,store⟩
  · obtain ⟨who,t,en,wait,found,blocked,num,_⟩ := Contracts.Attempt.call_resume dec seen
    have allowed := List.mem_map_of_mem (f := BitVec.toNat) (src.extra.stop.pid1_blocked_number (pid ▸ found) blocked)
    change (Engine.syscallNumber en.context).toNat ∈ ([0,1,20,34,42,61,230] : List Nat) at allowed
    rw [← num,nr] at allowed
    exact ((by decide : 62 ∉ ([0,1,20,34,42,61,230] : List Nat)) allowed).elim

end ProvableZdr.Gate.Proof.QuietRest
