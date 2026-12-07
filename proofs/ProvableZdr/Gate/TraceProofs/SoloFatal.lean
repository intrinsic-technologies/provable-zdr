import ProvableZdr.Gate.TraceProofs.RunDispatch
import LinuxUserProofs.VM.ExitStaged
import ProvableZdr.Gate.LinuxLemmas.Close

/-! The solo child's final pipe snapshot on the inline path through fatal exit. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection

/-- Removing the exiting task retains all pipes and erases precisely its TID. -/
theorem retire_task_fields (k : KernelData) (tid : Tid) (pid : ProcessId) :
    let retired := retireExitTask k tid pid
    retired.pipes = k.pipes ∧ retired.tasks = k.tasks.erase tid := by
  let fields := fun (s : KernelData) => (s.pipes,s.tasks)
  have signal : fields (k.retireSignalTarget pid tid) = fields k := by
    unfold KernelData.retireSignalTarget; split <;> rfl
  have leader (s : KernelData) : fields (s.rememberLeader pid) = fields s := by
    unfold KernelData.rememberLeader; split <;> rfl
  let ready := k.retireSignalTarget pid tid
  have kept : fields (if tid == pid.leaderTid then ready.rememberLeader pid else ready) = fields k := by
    split
    · exact (leader _).trans signal
    · exact signal
  exact ⟨congrArg Prod.fst kept,congrArg (fun f => f.2.erase tid) kept⟩

private theorem reparent_fields (k : KernelData) (children : List ProcessId) :
    let adopted := k.reparentChildren children none
    adopted.pipes = k.pipes ∧ adopted.tasks = k.tasks := by
  induction children generalizing k with
  | nil => exact ⟨rfl,rfl⟩
  | cons pid tail ih =>
    exact ih (k.modifyProcess pid fun p => {p with parentThread := none, externalParent := some .unknown})

private theorem prepared_pipes {k u : KernelData} {pid queue}
    (prepared : k.prepareParentNotification pid = .ok (u, queue)) : u.pipes = k.pipes := by
  unfold KernelData.prepareParentNotification at prepared
  simp only [pure, Except.pure] at prepared
  repeat' split at prepared
  all_goals first | contradiction | cases prepared; rfl

/-- Publishing a process exit preserves all pipes, including on autoreap. -/
theorem finish_process_pipes {k u : KernelData} {pid status reported events}
    (published : k.finishProcess pid status reported = .ok (u, events)) : u.pipes = k.pipes := by
  unfold KernelData.finishProcess at published
  simp only [bind, Except.bind, pure, Except.pure] at published
  split at published
  · contradiction
  · rename_i ret packet
    obtain ⟨next,queue⟩ := ret
    have kept := prepared_pipes packet
    cases queue <;> cases published <;> exact kept

/-- A successful notify stage of the sole, ordinary task preserves its pipes.
The parent and reparented children can have arbitrary modeled identities. -/
theorem last_notify_pipes {k : KernelData} {t : Tid} {task : Task} {work : Task.ExitWork}
    (current : k.current = some t) (found : k.task? t = some task) (alone : k.tasks.toList = [(t,task)])
    (ordinary : task.process ≠ .namespaceInit) (stage : work.stage = .notify)
    {next : Context} {out : Outcome} (ran : (Exit.advance work).run ⟨k,[],[],none,{}⟩ = .ok (out,next)) :
    next.kernel.pipes = k.pipes := by
  let retired := retireExitTask k t task.process
  let adopted := retired.reparentChildren (retired.childrenOf t) none
  have kept := retire_task_fields k t task.process
  have empty : retired.tasks.toList = [] := by
    have one : k.tasks.size = 1 := by rw [← Std.TreeMap.length_toList,alone]; rfl
    have member := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
    apply List.isEmpty_iff.mp
    rw [Std.TreeMap.isEmpty_toList,kept.2]
    simp [one,Std.TreeMap.contains_iff_mem.mpr member]
  have adoption := reparent_last retired t task (⟨k, [], [], none, {}⟩ : Context) empty
    (by simp [ordinary])
  have adoptedFields := reparent_fields retired (retired.childrenOf t)
  have gone : adopted.tasks.toList = [] := by rw [show adopted.tasks = retired.tasks from adoptedFields.2,empty]
  have caller : k.currentTask? = some task := by simp [KernelData.currentTask?,current,found]
  simp only [Exit.advance, getCurrent, getCurrentTask, current, caller, stage, StateT.run_bind,
    StateT.run_get, pure_bind, StateT.run_pure] at ran
  dsimp only [retired, retireExitTask] at adoption
  change _ = Except.ok (ε := Stop) (adopted, (⟨k,[],[],none,{}⟩ : Context)) at adoption
  rw [adoption] at ran
  change (Except.bind _ _) = _ at ran
  simp only [bind,Except.bind] at ran
  rw [gone] at ran
  simp only [List.any_nil,Bool.false_eq_true,ite_false] at ran
  have free : task.process.requireNotGlobalInit adopted.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,ordinary]
  change (StateT.bind (liftRequire (task.process.requireNotGlobalInit adopted.hostFacts.nestedPidNamespace)) _).run _ = _ at ran
  simp only [free,liftRequire] at ran
  cases group : adopted.process? task.process with
  | none => simp only [group] at ran; cases ran
  | some proc =>
    simp only [group] at ran
    generalize pub : adopted.finishProcess task.process _ _ = r at ran
    cases r with
    | error why => contradiction
    | ok pair =>
      obtain ⟨u,events⟩ := pair
      cases ran
      exact (finish_process_pipes pub).trans (adoptedFields.1.trans kept.1)

end ProvableZdr.Gate.FrameProofs
