import ProvableZdr.Gate.Proof.Machine.Pid1Install
import ProvableZdr.Gate.Proof.Machine.ScheduleRows

namespace ProvableZdr.Gate.Proof.Pid1Cases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Contracts.Reply

theorem blocked_writes_of_kept {s u : KernelState} (old : Pid1OutstandingWrite s)
    (waits : Coverage.WaitsKept s.external u.external)
    (opened : u.external.openFiles = s.external.openFiles) :
    ∀ e, Pid1BlockedWrite u e → ∃ ofd target,
      WriteFdView u e ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat ofd target ∧
      Pid1WriteTargetAt ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat target := by
  rintro e ⟨t,reason,ofd,hit,blocked,number,head⟩
  obtain ⟨b,was,ph⟩ := waits pid1 e reason ⟨t,hit,blocked⟩
  obtain ⟨before,target,v,good⟩ := old.2 e ⟨b,reason,ofd,was,ph,number,head⟩
  obtain rfl := Option.some.inj (head.symm.trans (v.blocked b reason was ph))
  refine ⟨ofd,target,⟨by simpa only [opened] using v.opened, ?_, ?_⟩,good⟩
  · intro task row pending
    obtain rfl := Option.some.inj (hit.symm.trans row)
    cases blocked.symm.trans pending
  · intro task wait row ph'
    obtain rfl := Option.some.inj (hit.symm.trans row)
    obtain rfl := (Task.Phase.blocked.inj (blocked.symm.trans ph')).2
    exact head

/-- The kernel still holds every pending or blocked write at its original description. -/
theorem writes_of_kept {s u : KernelState} (old : Pid1OutstandingWrite s)
    (waits : Coverage.WaitsKept s.external u.external)
    (calls : ∀ t e, u.external.task? pid1 = some t → t.phase = .syscall e →
      ∃ b, s.external.task? pid1 = some b ∧ b.phase = .syscall e ∧ b.fileTable = t.fileTable)
    (tables : u.external.fileTables = s.external.fileTables)
    (opened : u.external.openFiles = s.external.openFiles) : Pid1OutstandingWrite u := by
  constructor
  · rintro e n ⟨t,found,phase,number,arg⟩
    obtain ⟨b,was,ph,table⟩ := calls t e found phase
    obtain ⟨ofd,target,v,good⟩ := old.1 e n ⟨b,was,ph,number,arg⟩
    refine ⟨ofd,target,⟨by simpa only [opened] using v.opened, ?_, ?_⟩,good⟩
    · intro task hit pending
      have slot := v.pending b was ph
      simpa [descriptorId,found,was,KernelData.fileTable?,tables,table] using slot
    · intro task wait hit blocked
      obtain rfl := Option.some.inj (found.symm.trans hit)
      cases phase.symm.trans blocked
  · exact blocked_writes_of_kept old waits opened

/-- Surviving blocked session waits keep their descriptor under unchanged descriptor tables. -/
theorem blocked_session_of_kept {s u : KernelState} (old : Pid1BlockedSessionDescriptor s)
    (waits : Coverage.WaitsKept s.external u.external)
    (tables : u.external.fileTables = s.external.fileTables) : Pid1BlockedSessionDescriptor u := by
  intro task entry it found phase
  have retained : Pid1DescriptorRetains s it.file := by
    rcases phase with phase | phase
    · obtain ⟨b, was, ph⟩ := waits pid1 entry _ ⟨task, found, phase⟩
      exact old was (.inl ph)
    · obtain ⟨b, was, ph⟩ := waits pid1 entry _ ⟨task, found, phase⟩
      exact old was (.inr ph)
  obtain ⟨id, table, fd, desc, tabled, descriptor, file⟩ := retained
  exact ⟨id, table, fd, desc, by simpa only [KernelData.fileTable?, tables] using tabled, descriptor, file⟩

theorem schedule_writes {s u : KernelState} {es tid} (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) : Pid1OutstandingWrite u := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have kept := ScheduleRows.schedule ready step
  refine writes_of_kept mi.fds.2.1 kept.waits ?_ kept.tables kept.opened
  intro t e hit phase
  obtain ⟨b,was,rel⟩ := (ChildKept.schedule ready step).tasks pid1 t hit
  exact ⟨b,was,rel.2.2.1 e phase,rel.2.1.symm⟩

/-- An atomic syscall cannot be pending on the selected parent after a switch. -/
theorem schedule_ioctl {s u : KernelState} {es tid} (mi : MachineInv s)
    (other : s.external.current ≠ some tid)
    (step : Engine.step P s (.schedule tid) = .next u es) : ∀ n, Pid1NsmIoctl u n := by
  intro n
  have rows := ScheduleRows.schedule (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step
  refine ⟨?_, blocked_session_of_kept mi.fds.blockedSession rows.waits rows.tables⟩
  intro call number arg
  obtain ⟨sel,hit,phase⟩ := pendingSyscall_lookup call
  have kept := ChildKept.schedule (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step
  have current := kept.called pid1 call.task call.entry hit phase sel
  obtain ⟨b,was,rel⟩ := kept.tasks pid1 call.task hit
  have diff : tid ≠ pid1 := fun eq => other (eq ▸ current)
  have reject := VM.engine_schedule_other_pending (p := P) current was (rel.2.2.1 _ phase) diff
  rw [reject] at step
  contradiction

end ProvableZdr.Gate.Proof.Pid1Cases
