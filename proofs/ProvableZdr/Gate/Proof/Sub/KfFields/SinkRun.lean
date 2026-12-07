import ProvableZdr.Gate.Proof.Machine.Pid1RunFrame
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Storage
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Schedule

/-! # The pipe table across a run decision and a schedule decision

An instruction step keeps the pipe table (`run_pipes`, the pipe-table copy of `run_frame`): the
generated platform step changes the backing store or one task, a copy-on-write repair copies a file
page, a stack growth maps pages, and an unrepaired trap starts a group exit, which only edits
tasks and processes (`Stored.groupExit`). A schedule decision keeps it too (`schedule_pipes`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkRun
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

private theorem attempt_pipes {s u : KernelState} {tid} (i : StepInputs)
    (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u) : u.external.pipes = s.external.pipes := by
  apply Files.attempt_relation (fun k u => u.pipes = k.pipes) (fun ab bc => bc.trans ab) _ _ _ i task ran
  · intro initial last tsc fault ok
    obtain ⟨b,change⟩ := (ProvableZdr.Gate.FrameProofs.generatedPlatformFrame initial last tsc fault ok).changes
    generalize late : last.external = k at change ⊢
    rcases change with rfl | ⟨tid,t,trap,_,found,_,rfl⟩ <;> rfl
  · intro k u tid trap ran
    unfold Attempt.repairWrite? at ran
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
    obtain ⟨_,_,t,_,m,_,_,_,after,copied,rfl⟩ := ran
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copied
    rfl
  · intro k u tid trap fails ran
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some ran
    unfold StackGrowth.grow
    split <;> rfl

/-- A group exit keeps the pipe table. -/
theorem groupExit_pipes (k : KernelData) (pid proc status members) :
    (VM.startGroupExitMembers k pid proc status members).pipes = k.pipes := by
  have h := congrArg KernelData.pipes (KernelFrame.Stored.groupExit k pid proc status members).fields
  exact h

/-- An instruction step keeps the pipe table. -/
theorem run_pipes {s u : KernelState} {inputs es} (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) : u.external.pipes = s.external.pipes := by
  cases curr : s.external.current with
  | none => simp [Engine.step,curr] at step
  | some tid =>
    simp only [Engine.step,curr,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => rw [user] at step; contradiction
    | some task =>
      simp only [user] at step
      cases ran : Attempt.run P s task inputs with
      | completed next => rw [ran] at step; cases step; exact attempt_pipes inputs task (.inl ran)
      | syscall next =>
        simp only [ran] at step
        cases callerFound : next.external.userExecution? tid with
        | none => rw [callerFound] at step; contradiction
        | some caller =>
          rw [callerFound] at step
          cases step
          have a := attempt_pipes inputs task (.inr (.inl ran))
          exact a
      | trap fault next =>
        simp only [ran] at step
        cases atTid : next.external.taskAt? tid with
        | none => rw [atTid] at step; contradiction
        | some ref =>
          rw [atTid] at step
          obtain ⟨proc,sig,_,_,rfl⟩ := accepted_trap_groupExit mi task ran ref step
          exact (groupExit_pipes _ _ _ _ _).trans (attempt_pipes inputs task (.inr (.inr ⟨fault,ran⟩)))
      | reject => rw [ran] at step; contradiction
      | gap reason => rw [ran] at step; contradiction

/-- A schedule decision keeps the pipe table. -/
theorem schedule_pipes {s u : KernelState} {tid es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) : u.external.pipes = s.external.pipes := by
  have h := congrArg KernelData.pipes (KernelFrame.schedule mi step).stored.fields
  exact h

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkRun
