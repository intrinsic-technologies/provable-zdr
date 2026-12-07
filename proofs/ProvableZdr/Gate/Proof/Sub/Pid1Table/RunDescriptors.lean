import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.SiteFacts

namespace ProvableZdr.Gate.Proof.Pid1Cases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Contracts.Reply LinuxUser.Syscalls

/-- The source descriptor needed when a user-mode instruction first enters a write or ioctl. -/
structure RunIssueDescriptors (s u : KernelState) : Prop where
  write : Control.selected s → ∀ {e n}, Pid1PendingWrite u e n →
    (descriptorFile? s pid1 n).isSome = true
  ioctl : Control.selected s → ∀ call : KernelData.PendingSyscall u.external pid1,
    Engine.syscallNumber call.entry.context = 16 →
    ∃ f, descriptorFile? s pid1 ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat =
      some f ∧ f.target = .driver (.nsm 2) ∧ f.hasFlag Files.OpenFlags.O_PATH = false

private theorem run_descriptor_eq {s u : KernelState} {t inputs es} (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) (hit : u.external.task? pid1 = some t)
    (n : DescriptorNumber) : descriptorFile? u pid1 n = descriptorFile? s pid1 n := by
  have frame := run_frame mi step
  obtain ⟨b, was, table⟩ := (run_slots_back mi step).task t hit
  simp [descriptorFile?, hit, was, KernelData.fileTable?, table, frame.tables, frame.opened]

private theorem kind_of_slot {s : KernelState} {n f} {kind : OpenTarget → Prop}
    (slot : Pid1OptionalDescriptor s n kind) (lookup : descriptorFile? s pid1 n = some f) :
    kind f.target := by
  rcases slot with empty | ⟨g, found, kind⟩
  · simp [lookup] at empty
  · cases Option.some.inj (found.symm.trans lookup)
    exact kind

private theorem write_target_of_lookup {s : KernelState} {n : Nat} {f : OpenFile} («slots» : Pid1FdsSlots s)
    (found : descriptorFile? s pid1 n = some f) : Pid1WriteTargetAt n f.target := by
  obtain ⟨nsm, sock, model, p3, p4, p5, p6, p7, above⟩ := «slots»
  have lt : n < 8 := by
    by_cases small : n < 8
    · exact small
    · have high : 8 ≤ n := by omega
      simp [above n high] at found
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases kind_of_slot nsm found with h | h <;> simp [Pid1WriteTargetAt, h]
  · obtain ⟨id, h⟩ := kind_of_slot sock found
    simp [Pid1WriteTargetAt, h]
  · rcases kind_of_slot model found with h | ⟨id, h⟩ <;> simp [Pid1WriteTargetAt, h]
  · obtain ⟨id, h⟩ := kind_of_slot p3 found
    simp [Pid1WriteTargetAt, h]
  · obtain ⟨id, h⟩ := kind_of_slot p4 found
    simp [Pid1WriteTargetAt, h]
  · obtain ⟨id, h⟩ := kind_of_slot p5 found
    simp [Pid1WriteTargetAt, h]
  · obtain ⟨id, h⟩ := kind_of_slot p6 found
    simp [Pid1WriteTargetAt, h]
  · obtain ⟨id, h⟩ := kind_of_slot p7 found
    simp [Pid1WriteTargetAt, h]

private theorem run_selected_of_current {s u : KernelState} {inputs es}
    (step : Engine.step P s (.run inputs) = .next u es)
    (current : s.external.current = some pid1) : Control.selected s := by
  refine ⟨current, ?_⟩
  cases user : s.external.userExecution? pid1 with
  | none => simp [Engine.step, current, user] at step
  | some task => rw [TaskAt.lookup task.toTaskAt]; simpa using task.user

private theorem pending_before_other_run {s u : KernelState} {inputs es} (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) (idle : ¬ Control.selected s)
    (t : Task) (e : SyscallEntry) (hit : u.external.task? pid1 = some t)
    (phase : t.phase = .syscall e) :
    ∃ b, s.external.task? pid1 = some b ∧ b.phase = .syscall e ∧ b.fileTable = t.fileTable := by
  rcases ChildKept.run ProvableZdr.Gate.FrameProofs.generatedPlatformFrame mi.pid1.pid1Process
      mi.defaultActions step with kept | ⟨tid, mid, caller, entry, cur, kept, _, eq⟩
  · obtain ⟨b, was, rel⟩ := kept.tasks pid1 t hit
    exact ⟨b, was, rel.2.2.1 e phase, rel.2.1.symm⟩
  · have other : pid1 ≠ tid := fun same => idle (run_selected_of_current step (same ▸ cur))
    have midhit : mid.task? pid1 = some t := by simpa [eq, task?_setTask, other, Ne.symm other] using hit
    obtain ⟨b, was, rel⟩ := kept.tasks pid1 t midhit
    exact ⟨b, was, rel.2.2.1 e phase, rel.2.1.symm⟩

/-- All other descriptor obligations on a run are transported from the source or
supplied by the existing fork-arrival fact. -/
theorem calls_run_of_issue {h : List Edge} {s u : KernelState} {inputs es} (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s) (step : Engine.step P s (.run inputs) = .next u es)
    (issued : RunIssueDescriptors s u) : Pid1CallFds u := by
  have frame := run_frame mi step
  refine ⟨?_, ?_, ?_⟩
  · by_cases active : Control.selected s
    · refine ⟨?_, blocked_writes_of_kept mi.fds.2.1 frame.waits frame.opened⟩
      intro e n pending
      obtain ⟨f, live⟩ := Option.isSome_iff_exists.mp (issued.write active pending)
      obtain ⟨t, hit, phase, _, _⟩ := pending
      have kind := write_target_of_lookup mi.fds.1 live
      rw [← run_descriptor_eq mi step hit n] at live
      simp only [descriptorFile?, hit, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at live
      obtain ⟨table, tabled, desc, slot, opened⟩ := live
      refine ⟨desc.openFileId, f.target, ⟨⟨f, opened, rfl⟩, ?_, ?_⟩, kind⟩
      · intro task row ph
        simp only [descriptorId, hit, Option.bind_eq_bind, Option.bind_some, tabled, slot, Option.pure_def]
      · intro task wait row blocked
        obtain rfl := Option.some.inj (hit.symm.trans row)
        cases phase.symm.trans blocked
    · exact writes_of_kept mi.fds.2.1 frame.waits (pending_before_other_run mi step active)
        frame.tables frame.opened
  · intro n
    refine ⟨?_, blocked_session_of_kept mi.fds.blockedSession frame.waits frame.tables⟩
    rintro call nr rfl
    obtain ⟨cur, hit, phase⟩ := pendingSyscall_lookup call
    by_cases active : Control.selected s
    · obtain ⟨f, live, target, flag⟩ := issued.ioctl active call nr
      rw [← run_descriptor_eq mi step hit] at live
      simp only [descriptorFile?, hit, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at live
      obtain ⟨table, tabled, d, slot, opened⟩ := live
      exact ⟨table, by simp [KernelData.currentFileTable?, KernelData.currentTask?, cur, hit, tabled],
        ⟨_, d, f, slot, opened⟩, rfl, target, flag⟩
    · obtain ⟨b, was, ph, _⟩ := pending_before_other_run mi step active _ _ hit phase
      exact (active (run_selected_of_current step (mi.ioctlPending was nr (.inl ph)).1)).elim
  · intro selected pc nr
    apply ForkDescriptors.forth _ (run_slots_back mi step) frame.tables frame.opened selected
    by_cases already : Control.selected s ∧ s.RIP = 0x400214 ∧ s.regValue .rax = 57
    · exact mi.fds.2.2.2 already.1 already.2.1 already.2.2
    · exact sites.forkArrival (.inr ⟨inputs, rfl⟩) step already selected pc nr

end ProvableZdr.Gate.Proof.Pid1Cases
