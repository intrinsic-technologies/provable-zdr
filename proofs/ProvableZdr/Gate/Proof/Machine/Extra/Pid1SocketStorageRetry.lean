import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageProcess
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageRelease
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageIO

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.BootStorage
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

variable {shape : BootStorage.DescriptorStorage}
local notation "Tracked" => BootStorage.DescriptorStorage.Holds shape

private theorem childRetry (target addr usage) {c l : Context} {out}
    (h : (StorageIO.State shape) c.kernel) (ran : (Wait4.resume target addr usage).run c = .ok (out,l)) :
    Tracked l.kernel ∧ OnlyVsockSockets l.kernel := by
  refine ⟨waitScan target addr usage false h.1 ran,?_⟩
  cases Procs.WaitCall.scan ran with
  | unchanged v eq => exact eq ▸ h.2.2
  | parked act =>
    obtain ⟨_,_,_,_,_,_,_,changed⟩ := Contracts.Attempt.block_run_frame act
    exact changed ▸ h.2.2
  | reaped _ caller pid _ _ _ _ _ _ writes =>
    have same {k u} (m : Procs.MemoryFrame k u) : u.sockets = k.sockets := by cases m; rfl
    have change : l.kernel.sockets = c.kernel.sockets := (same writes).trans rfl
    intro sid sock row
    apply h.2.2 sid sock
    simpa only [KernelData.socket?,change] using row

private theorem chosen {tid t e w op} (gate : GateWait w) (pick : Resume.ChosenBody tid t e w op)
    {c l : Context} {out} (h : (StorageIO.State shape) c.kernel) (ran : op.run c = .ok (out,l)) :
    Tracked l.kernel ∧ OnlyVsockSockets l.kernel := by
  by_cases child : ∃ target a u, w = .child target a u
  · obtain ⟨target,a,u,rfl⟩ := child
    cases pick <;> rename_i eq <;> cases eq
    · cases ran; exact ⟨h.1,h.2.2⟩
    · exact childRetry target a u h ran
  · have done_ := StorageIO.chosen_nonchild gate (fun t a u eq => child ⟨t,a,u,eq⟩) pick h ran
    exact ⟨done_.1,done_.2.2⟩

private theorem retryTrace {k u tid t e w} (h : (StorageIO.State shape) k) (row : k.task? tid = some t)
    (gate : GateWait w) (trace : Resume.RetryTrace k u tid t e w) : Tracked u := by
  cases trace with
  | @intro op c mid out committed es pick source ran record release =>
    have ready := (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready)
      (entry := e) row h.2.1
    have start : (StorageIO.State shape) (Resume.started k tid t e) := ⟨h.1,ready,h.2.2⟩
    obtain ⟨stored,protocols⟩ := chosen gate pick (source ▸ start) ran
    have end_ : Tracked committed ∧ OnlyVsockSockets committed := by cases record <;> exact ⟨stored,protocols⟩
    let final := {committed with current := Resume.restoredSelection k committed out}
    exact released (k := final) end_.1 end_.2 release

/-- Retrying a gated wait can release existing descriptions. Stack growth,
reaping and a fatal transfer completion preserve the pre-fork storage. -/
theorem resume {s u : KernelState} {tid answers es} (prior : Tracked s.external) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : Tracked u.external := by
  obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨_,last,body,kernel⟩ := Resume.run_value ran
  change Tracked r.kernel
  rw [kernel]
  unfold Syscalls.resume at body
  let k := s.external
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_,facts⟩ := mi.procs
  apply Installs.retry_fields (P := fun g => Quiet k g ∧ Tracked g ∧ OnlyVsockSockets g) (Q := Tracked)
    _ _ ⟨.refl _,prior,mi.sockets⟩ body
  · rintro g id a n p kind ⟨q,h,net⟩
    exact ⟨q.trans (Quiet.grow ..),DescriptorStorage.grow h id a n p kind,by unfold StackGrowth.grow; split <;> exact net⟩
  · rintro c last value ⟨q,h,net⟩ ran
    unfold withDriverReleaseOnCompletion at ran
    have tail := Transfers.run_get_bind ran
    split at tail
    rotate_left
    · cases tail
    obtain ⟨_,mid,acted,tail⟩ := run_bind_ok tail
    have lookup : c.kernel.task? tid = k.task? tid := by simp only [KernelData.task?,q.tasks]
    have live := (Handled.of_quiet q).ready ready
    obtain ⟨t,e,w,row,phase,_,_,trace⟩ := Resume.resumeStep_trace live net
      (fun a saved w hit => facts.waits tid a saved w (lookup ▸ hit)) acted
    have m := retryTrace ⟨h,live,net⟩ row (facts.waits tid t e w (lookup ▸ row) phase) trace
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨answer,next,sweep,fin⟩ := run_bind_ok tail
      cases fin; cases answer
      exact driver m sweep
    · cases tail; exact m

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.BootStorage
