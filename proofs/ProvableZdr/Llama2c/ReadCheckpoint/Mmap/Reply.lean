import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.MapBody
import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.MapMemory

/-!
# Every reply to the checkpoint `mmap`

The checkpoint call `mmap(0, ckptLen, PROT_READ, MAP_PRIVATE, 3, 0)` on the reopened read-only
description. Every reply is rejected or is the effect of one `Mmap.Choice` (`chosenEffect`):
an error with the kernel unchanged, or the dense file installed at a candidate address.
-/

namespace ProvableZdr.Llama2c.ReadCheckpoint.Mmap
open LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs.VM
open ProvableZdr.Spec.Llama2c

/-- An installed checkpoint changes only the address spaces. -/
theorem chosen_keep {k : KernelData} (d : Source k) (id : AddressSpaceId) {sp} {m : Nat}
    (choice : Mmap.Choice sp m fileArgs (.ofFile fileArgs false)) :
    { (chosenEffect k id d.file.file choice).kernel with spaces := k.spaces } = k := by
  cases choice with
  | failed e => rfl
  | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces ≠ true) h).elim
  | allocated a =>
    have eq := (placementOfCandidate a.property).2
    have h := installOnlySpaces id (BitVec.ofNat 64 a.val) 3 d.contents d.dense
    unfold installed at h
    rw [eq] at h
    exact h

private theorem fieldsOf {a b : KernelData} (h : { a with spaces := b.spaces } = b) :
    a.openFiles = b.openFiles ∧ a.kvm = b.kvm ∧ a.tasks = b.tasks ∧ a.current = b.current ∧
      a.processes = b.processes ∧ a.backing = b.backing ∧ a.fileSystem = b.fileSystem ∧
      a.fileTables = b.fileTables ∧ a.ttys = b.ttys ∧ a.pipes = b.pipes ∧ a.time = b.time := by
  rw [← h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem chosen_fields {k : KernelData} (d : Source k) (id : AddressSpaceId) {sp} {m : Nat}
    (choice : Mmap.Choice sp m fileArgs (.ofFile fileArgs false)) :
    let k' := (chosenEffect k id d.file.file choice).kernel
    k'.openFiles = k.openFiles ∧ k'.kvm = k.kvm ∧ k'.tasks = k.tasks ∧ k'.current = k.current ∧
      k'.processes = k.processes ∧ k'.backing = k.backing ∧ k'.fileSystem = k.fileSystem ∧
      k'.fileTables = k.fileTables ∧ k'.ttys = k.ttys ∧ k'.pipes = k.pipes ∧ k'.time = k.time :=
  fieldsOf (chosen_keep d id choice)

theorem chosen_currentTask {k : KernelData} (d : Source k) (id : AddressSpaceId) {sp} {m : Nat}
    (choice : Mmap.Choice sp m fileArgs (.ofFile fileArgs false)) :
    (chosenEffect k id d.file.file choice).kernel.currentTask? = k.currentTask? := by
  obtain ⟨-, -, tasks, current, -⟩ := chosen_fields d id choice
  unfold KernelData.currentTask? KernelData.task?
  rw [tasks, current]

theorem chosen_noKvm {k : KernelData} (d : Source k) (id : AddressSpaceId) {sp} {m : Nat}
    (choice : Mmap.Choice sp m fileArgs (.ofFile fileArgs false)) (hk : NoKvm k) :
    NoKvm (chosenEffect k id d.file.file choice).kernel := by
  obtain ⟨o, v, -⟩ := chosen_fields d id choice
  exact ⟨fun i f h => hk.files i f (o ▸ h), (congrArg (fun s => s.vms.toList) v).trans hk.vms⟩

/-- `Syscalls.execute` of call 9 is the mmap handler under the release wrapper. -/
theorem execute_eq (k : KernelData) (raw : RawArguments) (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute k Mmap.number raw answers cpu =
      runOutcome k answers (withDriverReleaseOnReturn
        (Outcome.returns <$> Mmap.execute (Mmap.Arguments.decode raw))) cpu := rfl

/-- **Every reply to the checkpoint mmap**: rejected, or the effect of a choice. -/
theorem file_every {k : KernelData} (d : Source k) {task : Task} {sp : AddressSpace}
    (ht : k.currentTask? = some task) (hs : k.currentSpace? = some sp) (hk : NoKvm k)
    (raw : RawArguments) (decoded : Mmap.Arguments.decode raw = fileArgs)
    (answers : List Answer) (cpu : CpuInfo) :
    (∃ e, Syscalls.execute k Mmap.number raw answers cpu = .error (.input e)) ∨
      ∃ choice : Mmap.Choice sp k.placementFloor fileArgs (.ofFile fileArgs false),
        Syscalls.execute k Mmap.number raw answers cpu =
          .ok ⟨.returns (chosenEffect k task.space d.file.file choice).value,
            (chosenEffect k task.space d.file.file choice).kernel, []⟩ := by
  rw [execute_eq, decoded]
  have run := fileHandler d ht hs (ctx := ⟨k, answers, [], none, cpu⟩) rfl
  rcases Basic.Space.mmap_choice_read sp fileArgs (.ofFile fileArgs false) k answers cpu with ⟨e, he⟩ | ⟨choice, rest, hc⟩
  · left
    refine ⟨e, runOutcome_release_error k answers _ _ ?_⟩
    rw [run, he]; rfl
  · have ran : (Outcome.returns <$> Mmap.execute fileArgs).run ⟨k, answers, [], none, cpu⟩ =
        .ok (.returns (chosenEffect k task.space d.file.file choice).value,
          ⟨(chosenEffect k task.space d.file.file choice).kernel, rest, [], none, cpu⟩) := by
      rw [run, hc]; rfl
    have nk := chosen_noKvm d task.space choice hk
    have present : (chosenEffect k task.space d.file.file choice).kernel.currentTask?.isSome = true := by
      rw [chosen_currentTask, ht]; rfl
    rcases runOutcome_release_every (fun v k' => v = (chosenEffect k task.space d.file.file choice).value ∧
        k' = (chosenEffect k task.space d.file.file choice).kernel) ⟨rfl, rfl⟩ ran
        nk.allKvmReferenced present with h | ⟨v, k', ⟨rfl, rfl⟩, h⟩
    · exact .inl h
    · exact .inr ⟨choice, h⟩

/-- **Some reply returns**: any admitted failure `[.error e]`. -/
theorem file_some {k : KernelData} (d : Source k) {task : Task} {sp : AddressSpace}
    (ht : k.currentTask? = some task) (hs : k.currentSpace? = some sp) (hk : NoKvm k)
    (raw : RawArguments) (decoded : Mmap.Arguments.decode raw = fileArgs) (cpu : CpuInfo) (e : Errno)
    (allowed : (Mmap.Form.ofFile fileArgs false).mayFailWith fileArgs e = true) :
    Syscalls.execute k Mmap.number raw [.error e] cpu =
      .ok ⟨.returns (chosenEffect k task.space d.file.file (.failed e allowed : Mmap.Choice sp k.placementFloor fileArgs (.ofFile fileArgs false))).value,
        (chosenEffect k task.space d.file.file (.failed e allowed : Mmap.Choice sp k.placementFloor fileArgs (.ofFile fileArgs false))).kernel, []⟩ := by
  rw [execute_eq, decoded]
  have run := fileHandler d ht hs (ctx := ⟨k, [.error e], [], none, cpu⟩) rfl
  have rd : (Mmap.Choice.read sp k.placementFloor fileArgs (.ofFile fileArgs false)).run ⟨k, [.error e], [], none, cpu⟩ =
      .ok (.failed e allowed, ⟨k, [], [], none, cpu⟩) := by
    have hr : fileArgs.replaces = false := by decide
    have read : readAnswer.run ⟨k, [.error e], [], none, cpu⟩ =
        .ok (.error e, ⟨k, [], [], none, cpu⟩) := rfl
    rw [Mmap.Choice.read, StateT.run_bind, read]
    simp only [bind, Except.bind, hr, Bool.false_eq_true, ↓reduceDIte, allowed, StateT.run_pure]
    rfl
  have nk := chosen_noKvm d task.space (.failed e allowed : Mmap.Choice sp k.placementFloor fileArgs (.ofFile fileArgs false)) hk
  refine runOutcome_release_returns (cpu' := cpu) (growths := none) _ _ _ _ _ ?_
    nk.allKvmReferenced (by rw [chosen_currentTask, ht]; rfl)
  rw [run, rd]; rfl

end ProvableZdr.Llama2c.ReadCheckpoint.Mmap
