import ProvableZdr.Gate.Proof.Machine.BlockedSend

namespace ProvableZdr.Gate.Proof.Pid1BlockedSessionDescriptor
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A surviving send or receive retains its descriptor when the wait and file tables survive. -/
theorem of_kept {s u : KernelState} (old : Pid1BlockedSessionDescriptor s)
    (waits : Coverage.WaitsKept s.external u.external)
    (tables : u.external.fileTables = s.external.fileTables) : Pid1BlockedSessionDescriptor u := by
  intro t e it found blocked
  have back (reason : Wait) (phase : t.phase = .blocked e reason) :=
    waits pid1 e reason ⟨t, found, phase⟩
  have held : Pid1DescriptorRetains s it.file := by
    rcases blocked with receive | send
    · obtain ⟨b, hit, phase⟩ := back _ receive
      exact old hit (.inl phase)
    · obtain ⟨b, hit, phase⟩ := back _ send
      exact old hit (.inr phase)
  simpa only [Pid1DescriptorRetains, KernelData.fileTable?, tables] using held

/-- Running an instruction leaves the kernel's file tables intact, including on a fatal trap. -/
theorem run_fileTables {s u : KernelState} {i es} (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) : u.external.fileTables = s.external.fileTables := by
  let R (k v : KernelData) := v.fileTables = k.fileTables
  obtain same | ⟨_, owner, _, _, ref, _, _, ran, _, same, edge⟩ :=
    Files.run_relation_or_trapped R (fun inputs owner ran => by
      apply Files.attempt_relation R (fun h h' => h'.trans h) _ _ _ inputs owner ran
      · intro s v tsc fault step
        obtain ⟨b, change⟩ := (ProvableZdr.Gate.FrameProofs.generatedPlatformFrame s v tsc fault step).changes
        rcases change with eq | ⟨_, _, _, _, _, _, eq⟩ <;> rw [eq] <;> rfl
      · intro k v tid trap repaired
        unfold Attempt.repairWrite? at repaired
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repaired
        obtain ⟨_, _, t, _, _, _, _, _, _, copy, rfl⟩ := repaired
        have tables := (Quiet.cow_page k t.space (trap.cr2.toNat / BackingStore.pageSize)).tables
        rwa [copy, Option.getD_some] at tables
      · intro k v tid trap fails grown
        obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := growStack?_eq_some grown
        dsimp only [R]
        unfold StackGrowth.grow
        split <;> rfl) (fun _ _ same => same) step
  · exact same
  · obtain ⟨_, _, _, _, rfl⟩ := accepted_trap_groupExit mi owner ran ref edge
    exact (ScheduleRows.group_exit _ _ _ _ _).tables.trans same

/-- Syscall completion can discard a wait and deliver a signal. Every send or receive
still blocked afterwards has the handler's original descriptor. -/
theorem complete {p s u tid es} {r : Syscalls.Result}
    (ready : Files.DeliveryReady r.kernel) (normal : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (held : Pid1BlockedSessionDescriptor {s with external := r.kernel})
    (step : Engine.completeSyscall p s tid r = .next u es) : Pid1BlockedSessionDescriptor u := by
  have kept := ScheduleRows.complete ready normal step
  intro t e it row phase
  exact of_kept held kept.waits kept.tables row phase

end ProvableZdr.Gate.Proof.Pid1BlockedSessionDescriptor
