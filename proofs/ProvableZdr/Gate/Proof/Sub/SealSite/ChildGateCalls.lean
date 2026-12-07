import ProvableZdr.Gate.Proof.Sub.SealSite.ChildMarkerRetry

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs ChildCases

/-- The pending entry produced by a run is the measured syscall of the issuing child. -/
theorem arrival {h s w u es inputs tid task entry} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.run inputs) = .next u es)
    (child : tid ≠ Spec.Gate.pid1) (current : s.external.current = some tid)
    (found : u.external.task? tid = some task) (pending : task.phase = .syscall entry)
    (before : childExecutable u tid ≠ some 4) : ChildWrapperEntry entry := by
  have mi := src.machine
  let platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  have accepted := step
  simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false] at step
  cases user : s.external.userExecution? tid with
  | none => rw [user] at step; contradiction
  | some owner =>
    have was := TaskAt.lookup owner.toTaskAt
    have phase := Procs.user_of_isUser owner.user
    have impossible (frame : ChildKept s.external u.external) : False := by
      obtain ⟨prev, hit, keeps⟩ := frame.tasks tid task found
      cases Option.some.inj (was.symm.trans hit)
      have held := keeps.2.2.1 entry pending
      rw [phase] at held
      contradiction
    simp only [user] at step
    cases ran : Attempt.run P s owner inputs with
    | reject | gap => rw [ran] at step; contradiction
    | completed mid =>
      rw [ran] at step
      cases step
      exact (impossible (ChildKept.attempt platform inputs owner (.inl ran))).elim
    | trap fault mid =>
      simp only [ran] at step
      cases atRef : mid.external.taskAt? tid with
      | none => rw [atRef] at step; contradiction
      | some ref =>
        rw [atRef] at step
        obtain ⟨root, groups, threads⟩ :=
          Files.attempt_processes platform inputs owner (.inr (.inr ⟨fault, ran⟩))
        apply False.elim (impossible _)
        apply (ChildKept.attempt platform inputs owner (.inr (.inr ⟨fault, ran⟩))).trans
        apply ChildKept.trapped_default ref (root.trans mi.pid1.pid1Process.rootNamespace) _ _ step
        · obtain ⟨t, hit, group, _, _⟩ := mi.pid1.pid1Process.task
          apply Option.map_eq_some_iff.mp
          rw [threads, hit, Option.map_some, group]
        · intro proc present sig
          apply forcedHandler_of_disposition
          exact mi.defaultActions _ _ (by simpa only [KernelData.process?, groups] using present) sig
    | syscall mid =>
      simp only [ran] at step
      cases callerAt : mid.external.userExecution? tid with
      | none => rw [callerAt] at step; contradiction
      | some caller =>
        rw [callerAt] at step
        have frame := ChildKept.attempt platform inputs owner (.inr (.inl ran))
        have hit := TaskAt.lookup caller.toTaskAt
        obtain ⟨prev, prior, keeps⟩ := frame.tasks tid caller.task hit
        have image := childExecutable_of_task frame.exe hit prior keeps.1
        have same : childExecutable u tid = childExecutable mid tid := by
          cases step
          simp [childExecutable, task?_setTask, hit, KernelData.space?]
          rfl
        obtain ⟨site, member, pc, number, ready, setup, bytes⟩ :=
          issue inv src owner child (same.trans image ▸ before) ran
        have static : ∀ x ∈ preExecSites,
            (x.row.syscall, x.row.number) ∈ Coverage.syscallRows ∧
            x.row.number ∈ childGateNumbers ∧ x.row.syscall + 2 ≤ LinuxUserProofs.Memory.userLimit := by
          decide
        obtain ⟨row, allowed, low⟩ := static site member
        have model := Syscall.engineStep_syscall s tid owner.task inputs current was phase
          owner.spacePresent ready setup.lstar setup.sce bytes (pc ▸ low)
        obtain ⟨rfl, _⟩ := Step.Result.next.inj (accepted.symm.trans model)
        let saved := Syscall.entryOf (attemptState s inputs.bits)
        have lookup : (Syscall.pending s tid owner.task inputs.bits).external.task? tid =
            some {owner.task with phase := .syscall saved} := by
          simp [Syscall.pending, saved, Syscall.entryOf, task?_setTask]
        have taskEq := Option.some.inj (lookup.symm.trans found)
        have entryEq : saved = entry := Task.Phase.syscall.inj ((congrArg Task.phase taskEq).trans pending)
        rw [← entryEq]
        have nr : Engine.syscallNumber saved.context =
            Engine.syscallNumber (Machine.ThreadContext.capture s) := by
          change (((Machine.ThreadContext.capture (Syscall.afterSyscall (attemptState s inputs.bits))).get
            .rax).setWidth 32).setWidth 64 = _
          rw [Syscall.afterSyscall_rax]
          rfl
        refine ⟨⟨s.RIP, ?_, by simpa only [nr, pc, number] using row⟩, ?_⟩
        · exact congrArg SyscallReturnPoint.rip (Syscall.entryOf_returnPoint (attemptState s inputs.bits))
        · simpa only [nr, number] using allowed

theorem gateCallsRun {h s w u es inputs} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.run inputs) = .next u es) :
    ChildGateCalls u :=
  src.machine.childCalls.gate.of_run ProvableZdr.Gate.FrameProofs.generatedPlatformFrame src.machine.pid1.pid1Process
    src.machine.defaultActions step
    (fun _ _ _ child current found pending before =>
      arrival inv src step child current found pending before)

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
