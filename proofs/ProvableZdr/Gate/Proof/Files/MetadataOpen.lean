import ProvableZdr.Gate.Contracts.Launch.ExecMetadata
import ProvableZdr.Gate.Proof.Files.OpenTables

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

theorem launchMetadataAgrees_of_tree {a b : KernelData} (same : a.fileSystem = b.fileSystem) :
    launchMetadataAgrees a b := fun id _ => congrArg (fun fs : FileSystem => fs.metadata.get? id) same

/-- Recover the inner kernel and the choice from the last successful open
attempt. Each earlier stack-growth retry leaves the filesystem in place. -/
private theorem open_retry_effect (request : Open.Request) {ctx last : Context} {v}
    (ran : (growingStacks request.execute).run ctx = .ok (v,last)) :
    ∃ (k : KernelData) (rs : Open.Resources) (choice : Open.Choice k rs request),
      k.fileSystem = ctx.kernel.fileSystem ∧ last.kernel = (Open.effect k rs request choice).kernel := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · obtain ⟨k,rs,choice,tree,effect⟩ := ih _ _ ran
        refine ⟨k,rs,choice,?_,effect⟩
        unfold StackGrowth.grow at tree
        split at tree <;> exact tree
      · contradiction
    · rename_i value next ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      obtain ⟨rs,choice,_,effect,_⟩ := open_run_effect ok
      exact ⟨_,rs,choice,rfl,effect⟩
    · contradiction

/-- Dispatch preserves the inner kernel's filesystem through retries and
projects the actual open effect through driver release. -/
theorem open_dispatch_effect {k raw answers cpu result}
    (dispatch : Syscalls.execute k 2 raw answers cpu = .ok result) :
    ∃ (inner : KernelData) (rs : Open.Resources)
      (choice : Open.Choice inner rs (Open.Arguments.decode raw).toRequest),
      inner.fileSystem = k.fileSystem ∧ result.kernel.fileSystem =
        (Open.effect inner rs (Open.Arguments.decode raw).toRequest choice).kernel.fileSystem := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨_,_,_,_,ran,_,sweep,endState⟩ := dispatch_return which dispatch
  obtain ⟨k,rs,choice,tree,effect⟩ := open_retry_effect _ ran
  exact ⟨_,rs,choice,tree,(congrArg KernelData.fileSystem endState).trans
    ((driver_frame sweep).2.1.trans (congrArg KernelData.fileSystem effect))⟩

/-- Every accepted PID-1 open reply has the actual inner open effect on the
three launch inodes, including a failed open after creation or truncation. -/
theorem metadata_open_reply {s u : KernelState} {answers es c}
    (process : Pid1ProcessFacts s.external) (quiet : Cleanup.Pid1SignalsQuiet s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1)
    (nr : c.nr = 2) : LaunchMetadataEdge ⟨s,.reply answers,u,es⟩ := by
  obtain ⟨result,dispatch,complete⟩ := pid1_dispatch process step observed pid
  rw [nr] at dispatch
  obtain ⟨tasks,_,v,out⟩ := open_dispatch_tables dispatch
  have frame := quiet_complete_frame out (fun _ got =>
    quiet.not_pending (by simpa only [KernelData.task?,tasks] using got)) complete
  obtain ⟨k,rs,choice,tree,effect⟩ := open_dispatch_effect dispatch
  apply LaunchMetadataEdge.opened k result
    ⟨⟨c,answers,observed,pid,nr,rfl,dispatch⟩,launchMetadataAgrees_of_tree frame.filesystem⟩
    (launchMetadataAgrees_of_tree tree) rs _ choice
  exact launchMetadataAgrees_of_tree effect

end ProvableZdr.Gate.Proof.Files
