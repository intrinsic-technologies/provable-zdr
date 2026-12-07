import ProvableZdr.Gate.Proof.Files.WeightsResultHistory
import ProvableZdr.Gate.Proof.Files.CreateRun
import ProvableZdr.Gate.Proof.Files.CreateSchedule
import ProvableZdr.Gate.Proof.Files.WeightsWriteTasks
import ProvableZdr.Gate.Proof.Files.RandomTables

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- The two kernel records consulted before returning a file syscall to PID 1.
A clock sample can change other fields of both records. -/
def fileReturnView (k : KernelData) :=
  ((k.task? pid1).map (fun t => (t.rseq, t.signalPending)),
    (k.process? .namespaceInit).map Process.signalActions)

theorem fileReturnView_tables {k u : KernelData} (tasks : u.tasks = k.tasks)
    (procs : u.processes = k.processes) : fileReturnView u = fileReturnView k := by
  simp only [fileReturnView, KernelData.task?, KernelData.process?, tasks, procs]

theorem fileReturnView_modifyProcess (k : KernelData) (id : ProcessId) (f : Process → Process)
    (keep : ∀ p, (f p).signalActions = p.signalActions) :
    fileReturnView (k.modifyProcess id f) = fileReturnView k := by
  unfold fileReturnView
  change (_, ((k.processes.modify id f)[ProcessId.namespaceInit]?).map _) = _
  rw [Std.TreeMap.getElem?_modify]
  simp only [Std.compare_eq_iff_eq]
  split
  · subst id
    simp only [Option.map_map, Function.comp_def, keep]
    rfl
  · rfl

theorem fileReturnView_copy {k u : KernelData} {addr bytes} (h : k.copyToUser addr bytes = some u) :
    fileReturnView u = fileReturnView k :=
  fileReturnView_tables (congrArg Prod.fst (copy_to_user_process_tables h))
    (congrArg (fun p => p.2.2.2) (copy_to_user_process_tables h))

/-- A successful clock or I/O handler can copy to userspace across a stack-growth retry. -/
theorem fileReturnView_growing {α} (body : SysM α)
    (stay : ∀ {ctx next v}, body.run ctx = .ok (v,next) → fileReturnView next.kernel = fileReturnView ctx.kernel)
    {ctx next v} (ran : (growingStacks body).run ctx = .ok (v,next)) :
    fileReturnView next.kernel = fileReturnView ctx.kernel := by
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
      · have recurred := ih _ _ ran
        unfold StackGrowth.grow at recurred
        split at recurred <;> exact recurred
      · contradiction
    · rename_i value mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact stay ok
    · contradiction

end ProvableZdr.Gate.Proof.Files
