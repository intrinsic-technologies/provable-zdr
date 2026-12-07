import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRun

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame

/- The space-frame argument in CrossTask is indexed here by the parked
task's own address space, so it also applies when PID 1 runs. -/
private theorem otherSpace_Repair {k u : KernelData} {otherSpace : AddressSpaceId} {tid trap task}
    (found : k.task? tid = some task) (peer : task.space ≠ otherSpace)
    (repair : Attempt.repairWrite? k tid trap = some u) : u.space? otherSpace = k.space? otherSpace := by
  unfold Attempt.repairWrite? at repair
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repair
  obtain ⟨_,_,t,live,_,_,_,_,after,copy,rfl⟩ := repair
  cases Option.some.inj (live.symm.trans found)
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨sp,_,⟨mapping,store⟩,_,rfl⟩ := copy
  simp [KernelData.space?,KernelData.modifyTask,KernelData.modifySpace,Std.TreeMap.getElem?_modify,peer]

private theorem otherSpace_StackGrowth {k u : KernelData} {otherSpace : AddressSpaceId} {tid trap fails task}
    (found : k.task? tid = some task) (peer : task.space ≠ otherSpace)
    (growth : Attempt.growStack? k tid trap fails = some u) : u.space? otherSpace = k.space? otherSpace := by
  unfold Attempt.growStack? at growth
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at growth
  obtain ⟨_,_,t,live,outcome⟩ := growth
  cases Option.some.inj (live.symm.trans found)
  split at outcome <;> try contradiction
  cases outcome
  unfold StackGrowth.grow
  split
  · rfl
  · simp [KernelData.space?,KernelData.modifyTask,KernelData.modifySpace,KernelData.mapFreshPages,
      KernelData.allocateZeroed,KernelData.allocate,Std.TreeMap.getElem?_modify,peer]
private theorem otherSpace_Attempt {s : KernelState} {otherSpace : AddressSpaceId} {tid}
    (p : Machine.Platform) (task : KernelData.UserExecution s.external tid)
    (different : task.task.space ≠ otherSpace) (inputs : StepInputs) (acc : Attempt.Accelerators)
    (pass : GeneratedPassFrame p inputs acc) :
    AttemptPost (fun k => k.space? otherSpace = s.external.space? otherSpace ∧ TaskSpaceOrigins s.external k)
      (Attempt.run p s task inputs acc) := by
  have nz {k : KernelData} {t : Task} (orig : TaskSpaceOrigins s.external k) (live : k.task? tid = some t) :
      t.space ≠ otherSpace := by
    obtain ⟨old,found,same⟩ := orig tid t live
    have src : s.external.task? tid = some task.task := Option.get_mem task.present
    cases Option.some.inj (found.symm.trans src)
    exact fun eq => different (same.trans eq)
  unfold Attempt.run
  split
  · trivial
  apply attemptPost_restart
  · intro a b bits pre step
    have frame := pass a b bits step
    refine ⟨(by simpa only [KernelData.space?,frame.spaces] using pre.1),?_⟩
    intro i t seen
    obtain ⟨mid,known,space⟩ := frame.taskSpace i t seen
    obtain ⟨before,old,equal⟩ := pre.2 i mid known
    exact ⟨before,old,equal.trans space⟩
  · intro k trap u pre repair
    have found : (k.task? tid).isSome = true := by
      unfold Attempt.repairWrite? at repair
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at repair
      obtain ⟨_,_,t,seen,_⟩ := repair
      exact Option.isSome_of_eq_some seen
    have seen := Option.get_mem found
    exact ⟨(otherSpace_Repair seen (nz pre.2 seen) repair).trans pre.1,(privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.origins_copy) pre.2 repair⟩
  · intro k trap fails u pre growth
    have found : (k.task? tid).isSome = true := by
      unfold Attempt.growStack? at growth
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at growth
      obtain ⟨_,_,t,seen,_⟩ := growth
      exact Option.isSome_of_eq_some seen
    have seen := Option.get_mem found
    exact ⟨(otherSpace_StackGrowth seen (nz pre.2 seen) growth).trans pre.1,(privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.origins_grow) pre.2 growth⟩
  · exact ⟨rfl,fun _ t seen => ⟨t,seen,rfl⟩⟩
private theorem otherSpace_Run {s u : KernelState} {otherSpace : AddressSpaceId} {tid es}
    (p : Machine.Platform) (task : KernelData.UserExecution s.external tid) (different : task.task.space ≠ otherSpace)
    (inputs : StepInputs) (acc : Attempt.Accelerators) (pass : GeneratedPassFrame p inputs acc)
    (active : s.external.userExecution? tid = some task)
    (onTrap : ∀ (v : KernelState) trap (ref : KernelData.TaskAt v.external tid),
      Attempt.run p s task inputs acc = .trap trap v →
      Engine.trapped p v ref trap inputs.failingFrameGrowths = .next u es →
      u.external.space? otherSpace = v.external.space? otherSpace)
    (step : Engine.step p s (.run inputs) acc = .next u es) : u.external.space? otherSpace = s.external.space? otherSpace := by
  have post := otherSpace_Attempt p task different inputs acc pass
  simp only [Engine.step,task.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,active] at step
  cases ran : Attempt.run p s task inputs acc with
  | reject | gap => simp [ran] at step
  | completed v => simp only [ran] at step post; cases step; exact post.1
  | syscall v =>
    simp only [ran] at step post
    split at step <;> first | contradiction | (cases step; exact post.1)
  | trap tr v =>
    simp only [ran] at step post
    split at step <;> first | contradiction | exact (onTrap v tr _ ran step).trans post.1

theorem parent_run_space {h s w u i es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    {id : AddressSpaceId} (other : id ≠ ⟨0⟩) : u.external.space? id = s.external.space? id := by
  obtain ⟨ref,found,sid⟩ := inv.endpoint.refined.machine.user active
  apply otherSpace_Run P ref (fun eq => other (eq.symm.trans sid)) i (fun _ _ => {})
    (generatedPassFrame_of_platform ProvableZdr.Gate.FrameProofs.generatedPlatformFrame i) found _ step
  intro v trap row ran ended
  obtain ⟨p,sig,_,_,rfl⟩ := accepted_trap_groupExit mi ref ran row ended
  simp only [KernelData.space?,(Stored.groupExit ..).spaces]

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
