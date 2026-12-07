import ProvableZdr.Gate.Proof.Machine.Pid1CallFrames

namespace ProvableZdr.Gate.Proof.Pid1Cases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Contracts.Reply

structure DescriptorFrame (k u : KernelData) : Prop where
  tables : u.fileTables = k.fileTables
  opened : u.openFiles = k.openFiles
  waits : Coverage.WaitsKept k u

theorem DescriptorFrame.trans {a b c} (ab : DescriptorFrame a b) (bc : DescriptorFrame b c) : DescriptorFrame a c :=
  ⟨bc.tables.trans ab.tables,bc.opened.trans ab.opened,ab.waits.trans bc.waits⟩

private theorem attempt {s u : KernelState} {tid} (i : StepInputs)
    (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u) : DescriptorFrame s.external u.external := by
  apply Files.attempt_relation DescriptorFrame DescriptorFrame.trans _ _ _ i task ran
  · intro initial last tsc fault ok
    obtain ⟨b,change⟩ := (ProvableZdr.Gate.FrameProofs.generatedPlatformFrame initial last tsc fault ok).changes
    generalize late : last.external = k at change ⊢
    rcases change with rfl | ⟨tid,t,trap,_,found,_,rfl⟩
    · exact ⟨rfl,rfl,.same rfl⟩
    · exact ⟨rfl,rfl,(Coverage.WaitsKept.same (show ({initial.external with backing := b} : KernelData).tasks = initial.external.tasks from rfl)).trans
        (.setTask found (fun _ _ h => by cases h))⟩
  · intro k u tid trap ran
    unfold Attempt.repairWrite? at ran
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
    obtain ⟨_,_,t,_,m,_,_,_,after,copied,rfl⟩ := ran
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copied
    refine ⟨rfl,rfl,(Coverage.WaitsKept.same ?_).trans (.modifyTask _ _ _ (fun _ _ _ h => by cases h))⟩
    rfl
  · intro k u tid trap fails ran
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some ran
    unfold StackGrowth.grow
    split <;> exact ⟨rfl,rfl,(Coverage.WaitsKept.same rfl).trans (.modifyTask _ _ _ (fun _ _ _ h => by cases h))⟩

theorem run_frame {s u : KernelState} {inputs es} (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) : DescriptorFrame s.external u.external := by
  cases curr : s.external.current with
  | none => simp [Engine.step,curr] at step
  | some tid =>
    simp only [Engine.step,curr,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => rw [user] at step; contradiction
    | some task =>
      simp only [user] at step
      cases ran : Attempt.run P s task inputs with
      | completed next => rw [ran] at step; cases step; exact attempt inputs task (.inl ran)
      | syscall next =>
        simp only [ran] at step
        cases callerFound : next.external.userExecution? tid with
        | none => rw [callerFound] at step; contradiction
        | some caller =>
          rw [callerFound] at step
          cases step
          exact (attempt inputs task (.inr (.inl ran))).trans
            ⟨rfl,rfl,.setTask (TaskAt.lookup caller.toTaskAt) (fun _ _ h => by cases h)⟩
      | trap fault next =>
        simp only [ran] at step
        cases atTid : next.external.taskAt? tid with
        | none => rw [atTid] at step; contradiction
        | some ref =>
          rw [atTid] at step
          obtain ⟨proc,sig,_,_,rfl⟩ := accepted_trap_groupExit mi task ran ref step
          have f := ScheduleRows.group_exit next.external ref.task.process proc (.killed sig true) (next.external.threadsInOrder ref.task.process)
          exact (attempt inputs task (.inr (.inr ⟨fault,ran⟩))).trans ⟨f.tables,f.opened,f.waits⟩
      | reject => rw [ran] at step; contradiction
      | gap reason => rw [ran] at step; contradiction

end ProvableZdr.Gate.Proof.Pid1Cases
