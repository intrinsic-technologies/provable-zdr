import ProvableZdr.Gate.Proof.Machine.KernelFrame.BackedReplacement
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorHandler

namespace ProvableZdr.Gate.Proof.KernelFrame.AllEntriesBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Each accepted syscall either transports the old resolved entries or installs a
descriptor together with the open file it names. -/
theorem handler {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : AllEntriesBacked s.external) (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    AllEntriesBacked r.kernel := by
  have closed {ns : List Nat} (sub : ns ⊆ closedReplyNumbers)
      (member : (Engine.syscallNumber call.entry.context).toNat ∈ ns)
      (ops : DescriptorOps s.external r.kernel) : AllEntriesBacked r.kernel := by
    have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    have rows := (Handlers.closed ready mi.sockets (callerTargets mi call) (ioctlSite mi call) (sub member) ran).1
    exact old.of_rows rows.replied.tables ops.entries
  obtain ⟨_,facts⟩ := mi.procs
  rcases descriptor_call_cases _ (pending_census mi call) with n | n | n | n | n | n | n | n | n | n | n
  · exact closed (by decide) n (descriptor_memory mi call n ran)
  · exact closed (by decide) n (descriptor_transfer mi call n ran)
  · exact closed (by decide) n (descriptor_process_calls inv mi call n ran)
  · exact (devices_descriptor_result mi call n ran (fun _ => False)).2 old
  · rw [show Engine.syscallNumber call.entry.context = 2 from BitVec.eq_of_toNat_eq n] at ran
    exact (open_descriptor_result mi ran (fun _ => False)).2 old
  · exact old.replacement mi.pid1.noKvm mi.sockets (.inl (BitVec.eq_of_toNat_eq n)) ran
  · exact old.replacement mi.pid1.noKvm mi.sockets (.inr (BitVec.eq_of_toNat_eq n)) ran
  · have outcome := (fork_image_result mi call (BitVec.eq_of_toNat_eq n) ran).2
    cases outcome with
    | refused eq _ => exact eq ▸ old
    | made _ _ table made _ _ _ => exact old.copyTable table made.tables made.files (fun _ _ hit => hit)
  · exact (Procs.ExecCall.dispatch_descriptors mi facts call (BitVec.eq_of_toNat_eq n) ran).2.backed old
  · obtain ⟨_, eq | eq⟩ := Procs.arch_result mi call (BitVec.eq_of_toNat_eq n) ran
    all_goals rw [eq]; exact old.same
  · exact (Procs.ExitGroupCall.dispatch_with_descriptors mi facts call (BitVec.eq_of_toNat_eq n) ran).2.2 old

end ProvableZdr.Gate.Proof.KernelFrame.AllEntriesBacked
