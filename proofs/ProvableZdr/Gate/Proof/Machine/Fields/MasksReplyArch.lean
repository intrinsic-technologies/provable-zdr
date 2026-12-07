import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplySimple

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Setting the child's FS base preserves its signal mask and pending queue. -/
theorem arch_rows {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 158)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReadyRows r.kernel ∧ Walk.NoRestore r.outcome := by
  obtain ⟨other, rfl | rfl⟩ := Procs.arch_result mi call number ran
  · exact ⟨⟨Rows.of_fields mi.masks, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions⟩,
      fun _ _ => nofun, fun _ _ => nofun⟩
  · obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    refine ⟨⟨(Rows.of_fields mi.masks).set found _ ⟨id, fun _ => by simp [Task.exitWork,phase],
      fun _ _ mem _ => mem⟩, ⟨ready.root, ?_, ready.actions⟩⟩, fun _ _ => nofun, fun _ _ => nofun⟩
    rw [task?_setTask, ite_eq_right other]
    exact ready.init
end ProvableZdr.Gate.Proof.MaskSteps
