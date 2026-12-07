import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.ExtraDefs
import ProvableZdr.Gate.Proof.Machine.ChildResume

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A retry cannot leave an atomic syscall on the selected task. The resumed task was
off CPU, and the engine rejects the retry if a different selected task has a pending call. -/
theorem resume_no_selected_syscall {s u : KernelState} {tid answers es}
    (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es)
    {id} (call : KernelData.PendingSyscall u.external id) : False := by
  obtain ⟨result, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_, _, _, _, _, off, kept⟩ := Resume.resume_rows ready mi.sockets (facts.waits tid) ran
  obtain ⟨selected, row, phase⟩ := pendingSyscall_lookup call
  have current := kept.current _ selected
  by_cases same : id = tid
  · exact off (same ▸ current)
  · obtain ⟨before, found, back⟩ := kept.others id call.task same row
    rw [VM.engine_resume_pending tid answers current found (back.2.2.1 _ phase)] at step
    contradiction

/-- The NSM ioctl clause quantifies over selected pending syscalls. -/
theorem Pid1NsmIoctlCore.resume {s u : KernelState} {tid answers es n}
    (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es) :
    Pid1NsmIoctlCore u n := by
  intro call
  exact (resume_no_selected_syscall mi step call).elim

end ProvableZdr.Gate.Proof
