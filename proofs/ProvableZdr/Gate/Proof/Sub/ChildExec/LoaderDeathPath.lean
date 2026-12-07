import ProvableZdr.Gate.Proof.Sub.ChildExec.LoaderLookup
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SignalEvents

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.ExecIsolation

/-- A pre-exec child's loader-death observation names inode 4 and reads the native
NUL-terminated engine pathname. Stack checks run on the setup child's measured bytes. -/
theorem preExecExecPath : KfSigkill.PreExecExecPath := by
  intro h s w tid answers u es call inv off _ nr step
  refine ⟨execMemory inv off call nr,?_⟩
  have src := inv.sourceFacts
  have mi := src.machine
  obtain ⟨sel,row,phase⟩ := pendingSyscall_lookup call
  have pending : s.external.pendingSyscall? tid = some call := by
    rcases call with ⟨⟨present⟩,current,has⟩
    simp only [KernelData.pendingSyscall?, KernelData.taskAt?, present, dite_true, current, has]
    rfl
  have verdict : Engine.seccompVerdict s.external call = .allow := by
    simp [Engine.seccompVerdict,mi.seccomp tid call.task row]
  simp only [Engine.step,sel,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
    Engine.replySyscall,verdict] at step
  cases ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
  | error err => rw [ran] at step; cases err <;> contradiction
  | ok r =>
    rw [ran] at step
    have frame := KernelFrame.childExecveFilesFilters mi call nr ran
    rw [Extra.EngineReplay.completionEvents frame.1.1.ready frame.2 step]
    obtain ⟨S,start,_,literal⟩ := execPath call inv mi off pending nr
    have pathAt := literal s.external start
    obtain ⟨c,facts⟩ := mi.procs
    have peers : ((s.external.threadsInOrder call.task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
      rw [Procs.ExitGroupCall.members facts.leaders row]; simp
    have noGrow := CompleteNoGrowthProof.execNoGrowth call src off (pathState_at_exec inv src off call nr) pending nr
    rw [nr] at ran
    obtain ⟨last,body,events⟩ := Cleanup.OpenEvents.dispatch_outcome_events
      (body := fun args => growingStacks (Execve.execute args)) rfl ran
    rw [events]
    unfold growingStacks at body
    dsimp only [StateT.run] at body
    conv at body => lhs; whnf
    split at body
    · rename_i failed
      exact (noGrow _ _ _ _ _ rfl failed).elim
    · rename_i value mid accepted
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj body)
      exact Loader.execute_files (ctx := ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩) (last := mid) inv sel row phase off (.of_machine mi facts) peers pathAt rfl accepted
        (show Loader.FilesAt 4 [] from fun _ _ seen => by cases seen)
    · contradiction

end ProvableZdr.Gate.Proof.Sub.ChildExec
