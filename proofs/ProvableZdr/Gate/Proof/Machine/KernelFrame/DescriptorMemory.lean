import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorOps
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pause
import ProvableZdr.Gate.Proof.Machine.ProcessTaskCalls
import ProvableZdr.Gate.Proof.Machine.ProcessClock
import ProvableZdr.Gate.Proof.Machine.ProcessRandom
import ProvableZdr.Gate.Proof.Machine.ProcessMappings
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Procs

/-- Calls whose effects consist of a VM edit, a user copy, a timeout/clock update,
an NSM log entry, a limit change, or parking the caller for pause. -/
def descriptorMemoryCalls : List Nat := [10,11,12,16,34,117,119,218,228,302,318]

theorem descriptor_memory {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ descriptorMemoryCalls)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    DescriptorOps s.external r.kernel := by
  have free := mi.pid1.noKvm
  have ready := DescriptorOps.refl free
  simp only [descriptorMemoryCalls, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with n | n | n | n | n | n | n | n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 10 from BitVec.eq_of_toNat_eq n] at ran
    exact DescriptorOps.returning free (f := fun a => Memory.Mprotect.execute (.decode a)) rfl
      (protect_body_preserves DescriptorOps.memory _) ran
  · rw [show Engine.syscallNumber call.entry.context = 11 from BitVec.eq_of_toNat_eq n] at ran
    exact DescriptorOps.returning free (f := fun a => Memory.Munmap.execute (.decode a)) rfl
      (unmap_body_preserves DescriptorOps.memory _) ran
  · rw [show Engine.syscallNumber call.entry.context = 12 from BitVec.eq_of_toNat_eq n] at ran
    exact DescriptorOps.returning free (f := fun a => Memory.Brk.execute (.decode a)) rfl
      (break_body_preserves DescriptorOps.memory _) ran
  · have nr : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq n
    have site := ioctlSite mi call nr
    rw [nr] at ran
    apply DescriptorOps.dispatch (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ ran
    intro last out body
    exact (ioctl_body_preserves (S := DescriptorOps s.external) _ (fun _ _ _ _ _ _ h => DescriptorOps.grow h ..)
      DescriptorOps.memory (fun _ h => h.trans (.same h.free)) ready site body).1
  · rw [show Engine.syscallNumber call.entry.context = 34 from BitVec.eq_of_toNat_eq n] at ran
    rw [(pause_kernel call ran).1]
    obtain ⟨_, hit, phase⟩ := pendingSyscall_lookup call
    exact ready.setTask _ hit (fun _ => by simp [Task.exitWork, phase])
  · rw [show Engine.syscallNumber call.entry.context = 117 from BitVec.eq_of_toNat_eq n] at ran
    exact DescriptorOps.returning free (f := Setresid.execute .user) rfl
      (setresid_preserves _ _ (fun f => DescriptorOps.changingTask (fun t => {t with credentials := f t}) (fun _ => rfl))) ran
  · rw [show Engine.syscallNumber call.entry.context = 119 from BitVec.eq_of_toNat_eq n] at ran
    exact DescriptorOps.returning free (f := Setresid.execute .group) rfl
      (setresid_preserves _ _ (fun f => DescriptorOps.changingTask (fun t => {t with credentials := f t}) (fun _ => rfl))) ran
  · rw [show Engine.syscallNumber call.entry.context = 218 from BitVec.eq_of_toNat_eq n] at ran
    exact DescriptorOps.returning free (f := fun a => SetTidAddress.execute a.arg1) rfl
      (tid_address_preserves _ (DescriptorOps.changingTask (fun t => {t with clearChildTid := (Engine.syscallArguments call.entry.context).arg1}) (fun _ => rfl))) ran
  · rw [show Engine.syscallNumber call.entry.context = 228 from BitVec.eq_of_toNat_eq n] at ran
    apply DescriptorOps.returning free (f := fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl _ ran
    apply DescriptorOps.growing
    exact clock_body_preserves (property := DescriptorOps s.external) _ DescriptorOps.memory (fun _ _ h _ _ => h.trans (.same h.free))
      (fun v => DescriptorOps.changingTask (fun t => {t with processCpuSample := v}) (fun _ => rfl))
  · rw [show Engine.syscallNumber call.entry.context = 302 from BitVec.eq_of_toNat_eq n] at ran
    apply DescriptorOps.returning free (f := fun a => growingStacks (Prlimit64.execute (.decode a))) rfl _ ran
    exact DescriptorOps.growing (prlimit_body (fun copy h => h.memory (.copy copy))
      (fun _ _ _ _ h => h.trans (.same h.free)) _)
  · rw [show Engine.syscallNumber call.entry.context = 318 from BitVec.eq_of_toNat_eq n] at ran
    apply DescriptorOps.returning free (f := fun a => growingStacks (Getrandom.execute (.decode a))) rfl _ ran
    exact DescriptorOps.growing (random_body_preserves DescriptorOps.memory (fun h => h.trans (.same h.free)) _)

theorem engine_descriptor_memory {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ descriptorMemoryCalls)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) (exec : Tid → Prop) :
    EngineDescriptorFrame s r.kernel exec := by
  have subset : descriptorMemoryCalls ⊆ closedReplyNumbers := by decide
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have handled := (Handlers.closed ready mi.sockets (callerTargets mi call) (ioctlSite mi call) (subset member) ran).1
  exact (descriptor_memory mi call member ran).engine handled.replied exec

end ProvableZdr.Gate.Proof.KernelFrame
