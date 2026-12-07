import ProvableZdr.Gate.Proof.Files.ReleaseReferences
import ProvableZdr.Gate.Proof.Files.Reply

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The kernel tables that identify the task, its process, its filesystem context and its sockets. -/
def processContextTables (k : KernelData) := (k.tasks,k.sockets,k.fsContexts,k.processes)

private theorem fill (k : KernelData) (file indices) : processContextTables (k.fillHoles file indices) = processContextTables k := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u => processContextTables u = processContextTables k) _ _ rfl
  intro u ih _ _
  repeat' first | exact ih | split

private theorem sync (k : KernelData) (file) : processContextTables (k.syncFile file) = processContextTables k := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try rfl
  split <;> exact fill k file _

private theorem contents (k : KernelData) (file sz) :
    processContextTables (k.truncateFileContents file sz) = processContextTables k := by
  unfold KernelData.truncateFileContents
  split <;> first | rfl | exact sync _ file

private theorem trunc (k : KernelData) (file sz c) : processContextTables (k.truncateFile file sz c) = processContextTables k := by
  unfold KernelData.truncateFile
  split <;> first | rfl | exact contents k file sz

local macro "openSource" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.OpenReferences `ProvableZdr.Gate.Proof.Files.opened_source))

private theorem effect {k rs req} (choice : Open.Choice k rs req) :
    processContextTables (Open.effect k rs req choice).kernel = processContextTables k := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain ⟨rfl,_⟩ := openSource got
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split <;> first | rfl | exact trunc next file 0 rs.credentials
  | created => rfl
  | failed err why =>
    cases why <;> try rfl
    case truncation st => cases st <;> first | rfl | exact contents k _ 0

theorem open_effect_tasks {k rs req} (choice : Open.Choice k rs req) :
    (Open.effect k rs req choice).kernel.tasks = k.tasks :=
  congrArg Prod.fst (effect choice)

/-- Growing the user stack and retrying a handler preserves these same kernel tables. -/
theorem growing_process_context_tables {α} (body : SysM α)
    (preserves : ∀ {ctx next v}, body.run ctx = .ok (v,next) → processContextTables next.kernel = processContextTables ctx.kernel)
    {ctx next v} (ran : (growingStacks body).run ctx = .ok (v,next)) :
    processContextTables next.kernel = processContextTables ctx.kernel := by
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
      · rename_i stack found
        have recurred := ih _ _ ran
        unfold StackGrowth.grow at recurred
        split at recurred <;> exact recurred
      · contradiction
    · rename_i value mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact preserves ok
    · contradiction

/-- The driver sweep and every open effect leave task credentials and filesystem contexts in place. -/
theorem open_dispatch_process_tables {k raw answers cpu result}
    (done : Syscalls.execute k 2 raw answers cpu = .ok result) :
    result.kernel.tasks = k.tasks ∧ result.kernel.sockets = k.sockets ∧ result.kernel.fsContexts = k.fsContexts ∧
      result.kernel.processes = k.processes ∧ ∃ v, result.outcome = .returns v := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨v,last,space,post,ran,out,sweep,eq⟩ := dispatch_return which done
  have same : processContextTables last.kernel = processContextTables k := growing_process_context_tables _ (fun body => by
    obtain ⟨_,choice,_,actual,_⟩ := open_run_effect body
    rw [actual]
    exact effect choice) ran
  rw [eq]
  exact ⟨(driver_tasks sweep).trans (congrArg Prod.fst same),
    (driver_frame sweep).1.trans (congrArg (fun t => t.2.1) same),
    (driver_fs_contexts sweep).trans (congrArg (fun t => t.2.2.1) same),
    (driver_processes sweep).trans (congrArg (fun t => t.2.2.2) same),v,out⟩

theorem open_dispatch_task_contexts {k raw answers cpu result}
    (done : Syscalls.execute k 2 raw answers cpu = .ok result) :
    result.kernel.tasks = k.tasks ∧ result.kernel.sockets = k.sockets ∧ result.kernel.fsContexts = k.fsContexts ∧ ∃ v, result.outcome = .returns v := by
  obtain ⟨tasks,sockets,contexts,_,returns⟩ := open_dispatch_process_tables done
  exact ⟨tasks,sockets,contexts,returns⟩

theorem open_dispatch_tables {k raw answers cpu result}
    (done : Syscalls.execute k 2 raw answers cpu = .ok result) :
    result.kernel.tasks = k.tasks ∧ result.kernel.sockets = k.sockets ∧ ∃ v, result.outcome = .returns v := by
  obtain ⟨tasks,sockets,_,returned⟩ := open_dispatch_task_contexts done
  exact ⟨tasks,sockets,returned⟩

end ProvableZdr.Gate.Proof.Files
