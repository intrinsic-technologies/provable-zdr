import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.BlockedSession
import ProvableZdr.Gate.Proof.Machine.ChildCensus
import ProvableZdr.Gate.Proof.Machine.SleepDescriptors
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorBacked

namespace ProvableZdr.Gate.Proof.ChildFds
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem readWaits_of_rows {s u : KernelState} (old : BlockedReadPipe s)
    (waits : Coverage.WaitsKept s.external u.external)
    (tables : u.external.fileTables = s.external.fileTables)
    (resources : ∀ tid t e w, u.external.task? tid = some t → t.phase = .blocked e w →
      ∃ prev, s.external.task? tid = some prev ∧ t.fileTable = prev.fileTable ∧
        childExecutable u tid = childExecutable s tid) : BlockedReadPipe u := by
  intro tid t e w child engine found phase number
  obtain ⟨b, was, blocked⟩ := waits tid e w ⟨t, found, phase⟩
  obtain ⟨prev, prior, table, exe⟩ := resources tid t e w found phase
  cases Option.some.inj (was.symm.trans prior)
  obtain ⟨id, pipe, slot⟩ := old child (exe ▸ engine) was blocked number
  exact ⟨id, pipe, by simpa only [descriptorId, found, was, Option.bind_eq_bind, Option.bind_some, table, KernelData.fileTable?, tables] using slot⟩

theorem readWaits_schedule {h s w u es tid} (_inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) : BlockedReadPipe u := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have rows := ScheduleRows.schedule ready step
  apply readWaits_of_rows mi.childFds.readWaits rows.waits rows.tables
  intro id t _ _ found _
  have frame := ChildKept.schedule ready step
  obtain ⟨prev, was, kept⟩ := frame.tasks id t found
  exact ⟨prev, was, kept.2.1, childExecutable_of_task frame.exe found was kept.1⟩

theorem readWaits_run {h s w u es i} (_inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) : BlockedReadPipe u := by
  apply readWaits_of_rows mi.childFds.readWaits (Coverage.WaitsKept.run mi step)
    (Pid1BlockedSessionDescriptor.run_fileTables mi step)
  intro id t e wait found blocked
  rcases ChildKept.run ProvableZdr.Gate.FrameProofs.generatedPlatformFrame mi.pid1.pid1Process
      mi.defaultActions step with frame | ⟨tid, mid, caller, entry, _, frame, _, eq⟩
  · obtain ⟨prev, was, kept⟩ := frame.tasks id t found
    exact ⟨prev, was, kept.2.1, childExecutable_of_task frame.exe found was kept.1⟩
  · have lookup := found
    rw [eq, task?_setTask] at lookup
    split at lookup
    · cases lookup
      cases blocked
    · obtain ⟨prev, was, kept⟩ := frame.tasks id t lookup
      exact ⟨prev, was, kept.2.1, childExecutable_of_task (by rw [eq]; exact frame.exe)
        found was kept.1⟩

/-- A PID 1 retry on any remaining wait preserves the blocked engine child's pipe descriptor. -/
theorem readWaits_resume {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (otherWait : ∀ task entry it, s.external.task? pid1 = some task →
      task.phase ≠ .blocked entry (.socket (.vsock (.receive it))))
    (otherSleep : ∀ task entry wait, s.external.task? pid1 = some task →
      task.phase = .blocked entry wait → ¬ SleepOrPause wait) : BlockedReadPipe u :=
  (KernelFrame.resume mi step).peerRead mi.childFds.readWaits

end ProvableZdr.Gate.Proof.ChildFds
