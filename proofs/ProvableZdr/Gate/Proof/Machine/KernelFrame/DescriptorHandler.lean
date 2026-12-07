import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorClose
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorDevices
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorLifetime
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorMemory
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorOpen
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorTransfers
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorWait
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkImage

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser

theorem descriptor_call_cases : ∀ n ∈ childReplyNumbers, n ∈ descriptorMemoryCalls ∨ n ∈ [0,1,19,20] ∨
      n ∈ [8,9,42,61,62,230] ∨ n ∈ [41,293] ∨ n = 2 ∨ n = 3 ∨ n = 33 ∨ n = 57 ∨
      n = 59 ∨ n = 158 ∨ n = 231 := by decide

/-- All accepted pending handlers preserve the live engine's standard descriptors.
An installing exec carries each non-close-on-exec entry into its new table. -/
theorem engine_descriptor_handler {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    {tid answers r} (call : KernelData.PendingSyscall s.external tid) (reply : d = .reply answers)
    (pending : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    EngineDescriptorFrame s r.kernel (fun id => id = tid ∧ Engine.syscallNumber call.entry.context = 59) := by
  have done_ := completed_pending mi step call reply pending ran
  rcases descriptor_call_cases _ (pending_census mi call) with n | n | n | n | n | n | n | n | n | n | n
  · exact engine_descriptor_memory mi call n ran _
  · exact engine_descriptor_transfer mi call n ran _
  · exact engine_descriptor_process inv mi call n ran _
  · exact engine_descriptor_devices mi call n ran _
  · rw [show Engine.syscallNumber call.entry.context = 2 from BitVec.eq_of_toNat_eq n] at ran
    exact engine_descriptor_open mi ran _
  · exact engine_descriptor_close mi call (BitVec.eq_of_toNat_eq n) ran _
  · exact engine_descriptor_dup mi call (BitVec.eq_of_toNat_eq n) ran _
  · exact engine_descriptor_fork mi call pending (BitVec.eq_of_toNat_eq n) ran _
  · exact engine_descriptor_exec mi call (BitVec.eq_of_toNat_eq n) ran done_
  · exact engine_descriptor_arch mi call (BitVec.eq_of_toNat_eq n) ran _
  · exact engine_descriptor_exitGroup mi call (BitVec.eq_of_toNat_eq n) ran done_ _

end ProvableZdr.Gate.Proof.KernelFrame
