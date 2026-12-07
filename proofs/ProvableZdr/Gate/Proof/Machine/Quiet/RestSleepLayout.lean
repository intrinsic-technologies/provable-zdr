import ProvableZdr.Gate.Proof.Machine.Quiet.RestHandlerLayout
import ProvableZdr.Gate.Proof.Machine.Extra.SleepReply
import ProvableZdr.Gate.Contracts.Reply.QuietKernel

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Extra.KernelStop

private theorem sleep_timer {entry reason}
    (saved : ParentWaitArgs entry reason) (nr : Engine.syscallNumber entry.context = 230) :
    ∃ timer, reason = .sleep timer := by
  cases reason <;> simp_all [ParentWaitArgs]
  all_goals repeat' first | split at saved | contradiction | simp_all

/-- A nanosleep checks its request across native stack-growth retries, then
changes only the task and clock. Waking the timer parks the completed parent. -/
theorem sleep_layout {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (seen : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 230) :
    ReturnLayout h ⟨s,d,u,es⟩ := by
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    apply reply_layout_of_storage inv src target step seen pid
    intro r ran
    rw [nr] at ran
    obtain ⟨last,raw,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release
      (body := fun x => growingStacks (Time.Nanosleep.execute (.decode x))) rfl ran
    have storage := ImageStorage.growing (op := Time.Nanosleep.execute (.decode c.args))
      (fun {_ _ _ _ _} pk failure => ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
        ProvableZdr.Gate.Proof.PrefixSyscalls.sleepBody_cur) (fun _ => False) _ _).grew pk rfl failure)
      (fun {ctx next value} pk ok => by
        have same := sleep_body_memory _ ok
        have spaces := congrArg KernelData.spaces same
        have store := congrArg KernelData.backing same
        have files := congrArg KernelData.openFiles same
        have kvm := congrArg (fun k : KernelData => k.drivers.kvm) same
        change next.kernel.openFiles = ctx.kernel.openFiles at files
        change next.kernel.drivers.kvm = ctx.kernel.drivers.kvm at kvm
        refine ⟨.same spaces store, ?_⟩
        exact ⟨fun id f found => pk.noKvm.files id f (files ▸ found),kvm ▸ pk.noKvm.vms⟩)
      (src.extra.prefixData src.machine) raw
    exact (release storage.2) ▸ storage.1
  · change d = .resume c.tid a at dec
    rw [pid] at dec
    subst d
    obtain ⟨_,t,en,reason,found,blocked,num,_⟩ := Contracts.Attempt.call_resume rfl seen
    obtain ⟨timer,rfl⟩ := sleep_timer (src.extra.stop.pid1WaitArgs found blocked)
      (BitVec.eq_of_toNat_eq (num.symm.trans nr))
    obtain ⟨time,endState,_⟩ := Contracts.Reply.release_sleep_kernel inv rfl found blocked
      (pid1_resume_off_cpu found blocked step) step
    exact (ImageStorage.same (k := s.external) (u := u.external) (by rw [endState]; rfl)
      (by rw [endState]; rfl)).layout inv (InvariantExtra.prefixRest_step inv src target step).1.bssValid

end ProvableZdr.Gate.Proof.QuietRest
