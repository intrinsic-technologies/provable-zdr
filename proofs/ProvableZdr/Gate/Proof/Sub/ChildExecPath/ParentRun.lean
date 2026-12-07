import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Isolation

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame

private abbrev ParentSpace (k : KernelData) := ∀ t, k.task? pid1 = some t → t.space = ⟨0⟩

private def ParentPass (pb : Nat) (k u : KernelData) : Prop :=
  k.current = some pid1 → ParentSpace k → PageAlloc k → ChildPage k pb →
  u.current = some pid1 ∧ ParentSpace u ∧ PageAlloc u ∧ ChildPage u pb ∧
    ∀ off < BackingStore.pageSize, u.backing.read pb off = k.backing.read pb off

private theorem ParentPass.trans {k m u pb} (first : ParentPass pb k m) (last : ParentPass pb m u) : ParentPass pb k u := by
  intro current parent alloc page
  obtain ⟨cur,space,bounds,safe,read⟩ := first current parent alloc page
  obtain ⟨cur',space',bounds',safe',read'⟩ := last cur space bounds safe
  exact ⟨cur',space',bounds',safe',fun off low => (read' off low).trans (read off low)⟩

private theorem ParentPass.of_step {k u pb} (frame : PageStep k u) (cur : u.current = k.current)
    (read : k.current = some pid1 → ParentSpace k → ChildPage k pb →
      ∀ off < BackingStore.pageSize, u.backing.read pb off = k.backing.read pb off) : ParentPass pb k u := by
  intro current parent alloc page
  have step := frame alloc
  refine ⟨cur.trans current,?_,alloc.step step,page.of_frame step,read current parent page⟩
  intro t found
  obtain ⟨prior,atPrior,space⟩ := step.tasks pid1 t found
  exact space.symm.trans (parent _ atPrior)

private theorem parent_attempt (pb : Nat) {s u : KernelState} {tid} (i : StepInputs)
    (ref : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s ref i = .completed u ∨ Attempt.run P s ref i = .syscall u ∨
      ∃ trap, Attempt.run P s ref i = .trap trap u) : ParentPass pb s.external u.external := by
  apply Files.attempt_relation (ParentPass pb) ParentPass.trans _ _ _ i ref ran
  · intro s u stamp fault done_
    have gen := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame s u stamp fault done_
    apply ParentPass.of_step (PageStep.generated ProvableZdr.Gate.FrameProofs.generatedPlatformFrame s u stamp fault done_)
    · obtain ⟨_, eq | ⟨_,_,_,_,_,_,eq⟩⟩ := gen.changes <;> rw [eq] <;> rfl
    · intro cur parent page
      apply (GeneratedOmit.generated_omit_page s u stamp fault pb _ done_).page
      intro sp vm
      unfold KernelData.currentSpace? KernelData.currentTask? at vm
      rw [cur,Option.bind_some] at vm
      obtain ⟨t,found,look⟩ := Option.bind_eq_some_iff.mp vm
      exact page.parent sp (parent _ found ▸ look)
  · intro k v tid trap fixed
    apply ParentPass.of_step (PageStep.repairWrite fixed)
    all_goals
      unfold Attempt.repairWrite? at fixed
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at fixed
      obtain ⟨_,_,task,_,_,_,_,_,mid,copy,rfl⟩ := fixed
    · unfold KernelData.copyFilePage at copy
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
      obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
      rfl
    · exact fun _ _ safe _ hoff => BssStep.copyFilePage_read_below (u := mid) copy safe.allocated hoff
  · intro k v tid trap fails grow
    apply ParentPass.of_step (PageStep.growStack parentGrowth grow)
    all_goals obtain ⟨_,_,task,start,count,perm,kind,_,_,rfl⟩ := growStack?_eq_some grow
    · unfold StackGrowth.grow; split <;> rfl
    · exact fun _ _ safe off hoff => VM.stackGrowth_read_below k task.space start count pb off perm kind safe.allocated hoff

/-- Every accepted PID-1 instruction preserves the bytes in a child's
original private backing page, including repair and stack-growth retries. -/
theorem ChildPage.parent_run {h s w u pb i es} (page : ChildPage s.external pb)
    (inv : Invariant installed h s w) (mi : MachineInv s) (current : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es) :
    ChildPage u.external pb ∧ ∀ off < BackingStore.pageSize, u.external.backing.read pb off = s.external.backing.read pb off := by
  have preserve := Files.run_relation_or_trapped (ParentPass pb) (parent_attempt pb) (fun caller entry first =>
    first.trans (ParentPass.of_step (.setTask _ _ _ (TaskAt.lookup caller.toTaskAt) rfl) rfl (fun _ _ _ _ _ => rfl))) step
  have parent : ParentSpace s.external := inv.endpoint.refined.machine.images.taskSpace
  refine ⟨page.of_frame ((KernelFrame.run mi step).pages mi.peerPages.2),?_⟩
  rcases preserve with kept | ⟨_,task,mid,trap,ref,_,_,ran,_,kept,fatal⟩
  · exact (kept current parent mi.peerPages.2 page).2.2.2.2
  · obtain ⟨p,signal,_,_,rfl⟩ := accepted_trap_groupExit mi task ran ref fatal
    rw [(Stored.groupExit mid.external ref.task.process p (.killed signal true) (mid.external.threadsInOrder ref.task.process)).backing]
    exact (kept current parent mi.peerPages.2 page).2.2.2.2

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
