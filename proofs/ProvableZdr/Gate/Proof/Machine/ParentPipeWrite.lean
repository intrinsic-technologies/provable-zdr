import ProvableZdr.Gate.Contracts.Descriptors.BlockedWrite
import ProvableZdr.Gate.Proof.Machine.ProcessWrite
import ProvableZdr.Gate.Proof.Machine.Pid1Phase

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserPrelude Contracts.Reply

/-- A parked pipe writer pins an open pipe file. Its descriptor class only depends on
the saved descriptor number and on the file being a pipe. -/
private theorem outstanding_pipe {s : KernelState} {t e w id}
    (valid : s.external.tasksValid = true) (row : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked e w) (wait : PipeWriteWait id w)
    (other : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat ≠ 1) :
    Pid1OutstandingWrite s ∧ Pid1BlockedSessionDescriptor s := by
  have well := (privconst% ProvableZdr.Gate.Proof.MachineProcsSleep
    ProvableZdr.Gate.Proof.Procs.blocked_valid) valid row phase
  have holds : (s.external.openFiles.openFiles.get? id).any
      (fun f => f.target.testPipe matches .is _) = true := by
    cases wait with
    | scalar => exact well
    | vector => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp well).1).1).1
  obtain ⟨f, opened, p, pipe⟩ : ∃ f, s.external.openFiles.openFiles.get? id = some f ∧
      ∃ p, f.target = .pipe p := by
    cases hit : s.external.openFiles.openFiles.get? id with
    | none => rw [hit] at holds; cases holds
    | some f =>
      refine ⟨f, rfl, ?_⟩
      rw [hit, Option.any_some] at holds
      cases target : f.target <;> simp [target, OpenTarget.testPipe] at holds ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro entry n ⟨task, found, pending, _⟩
    cases Option.some.inj (row.symm.trans found)
    cases phase.symm.trans pending
  · rintro entry ⟨task, reason, _, found, blocked, _⟩
    cases Option.some.inj (row.symm.trans found)
    cases (Task.Phase.blocked.inj (phase.symm.trans blocked)).1
    refine ⟨id, .pipe p, WriteFdView.of_blocked row phase wait.held ⟨f, opened, pipe⟩ _, ?_⟩
    exact ⟨fun same => (other same).elim, fun _ => .inr ⟨p, rfl⟩, fun _ => ⟨p, rfl⟩,
      fun _ _ => nofun⟩
  · intro task entry it found blocked
    cases Option.some.inj (row.symm.trans found)
    cases wait <;> rcases blocked with h | h <;> rw [phase] at h <;> cases h

/-- A scalar write to a pipe which blocks keeps the OFD selected by the pending
descriptor. This handles both representations of the writer wait. -/
theorem parent_blocked_pipe_write {h s w u es answers r table p}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (d : Syscalls.Files.DescriptorContext s.external table)
    (write : Engine.syscallNumber call.entry.context = 1)
    (fd : ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = d.descriptor)
    (files : s.external.currentFileTable? = some table) (target : d.openFile.target = .pipe p)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r)
    (blocked : r.outcome = .blocked) (done_ : Engine.completeSyscall P s pid1 r = .next u es)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Pid1OutstandingWrite u ∧ Pid1BlockedSessionDescriptor u := by
  rw [write] at ran
  obtain ⟨t, e, reason, row, phase, held⟩ := blocked_pipe_reply d fd files target ran blocked done_
  obtain ⟨_, facts⟩ := mi.procs
  apply outstanding_pipe (Procs.TransferCall.writeCompleted mi facts call ran done_).tasks row phase held
  obtain ⟨curr, lookup, syscall⟩ := pendingSyscall_lookup call
  obtain ⟨old, was, kept | ⟨_, parked⟩⟩ := (Pid1Phase.reply inv mi step).task t row
  · cases Option.some.inj (lookup.symm.trans was)
    rcases (show Coverage.Carries t.phase e from .inr (.inl ⟨reason, phase⟩)).of_kept kept with
      eq | ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [syscall] at eq <;> cases eq
    intro one
    have socket := mi.fds.1.2.1
    have inTable : s.external.fileTable? call.task.fileTable = some table := by
      simpa only [KernelData.currentFileTable?, KernelData.currentTask?, curr, lookup, Option.bind_some] using files
    have atOne : descriptorFile? s pid1 1 = some d.openFile := by
      rw [← one, fd]
      simp only [descriptorFile?, lookup, Option.bind_eq_bind, Option.bind_some, inTable,
        d.descriptorPresent, d.openFilePresent]
    rcases socket with empty | ⟨file, got, sid, kind⟩
    · rw [atOne] at empty
      cases empty
    · cases Option.some.inj (atOne.symm.trans got)
      cases target.symm.trans kind
  · rw [phase] at parked
    cases parked

end ProvableZdr.Gate.Proof
