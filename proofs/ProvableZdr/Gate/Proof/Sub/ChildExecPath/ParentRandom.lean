import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentIO
import ProvableZdr.Gate.Proof.Machine.ProcessRandom

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

namespace ParentAction
variable {S : KernelData → Prop}

theorem mapList {α β : Type} (f : α → SysM β) (xs : List α) (item : ∀ x, ParentAction S (f x)) :
    ParentAction S (xs.mapM f) := by
  induction xs with
  | nil => exact ret []
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact bind (item x) (fun y => bind ih (fun tail => ret (y :: tail)))

theorem setContext (c : Context) (held : S c.kernel) : ParentAction S (set c) :=
  of_noGrowth (by rintro _ _ _ _ ⟨⟩; exact held) (by rintro _ _ _ _ _ ⟨⟩)

end ParentAction

namespace ParentState
variable {base : KernelData}
local notation "Acts" => ParentAction (ParentState base)

private theorem randomBytes (n : Nat) : Acts
    ((privconst% LinuxUser.Syscalls.Getrandom LinuxUser.Syscalls.Getrandom.readBytes) n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Getrandom `LinuxUser.Syscalls.Getrandom.readBytes))))
  have missing {α : Type} : Acts (throw (.input .missing) : SysM α) :=
    ParentAction.of_noGrowth (Files.WriteActions.KernelKeeps.stop _) Files.NoGrowth.missing
  have answers : Acts (readAnswers n) := by
    unfold readAnswers
    with_reducible apply ParentAction.inspect
    intro c h
    repeat' first
      | with_reducible apply missing
      | with_reducible exact ParentAction.setContext _ h
      | parent_packet
  refine ParentAction.bind answers (fun items => ?_)
  repeat' first
    | with_reducible apply missing
    | with_reducible apply ParentAction.mapList; intro x
    | parent_packet

private theorem randomEffect {base k : KernelData} {args bs result} (h : ParentState base k)
    (actual : Getrandom.complete k args bs = some result) : ParentState base result.kernel := by
  let u : KernelData := if !args.has Getrandom.GRND_INSECURE then {k with randomReady := true} else k
  have ready : ParentState base u := by unfold u; split <;> first | exact h | exact h.tables
  unfold Getrandom.complete at actual
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at actual
  obtain ⟨_,_,rest⟩ := actual
  split at rest <;> simp only [Option.bind_eq_some_iff,Option.some.injEq] at rest
  · obtain ⟨_,_,rfl⟩ := rest
    exact ready
  · obtain ⟨next,copied,rfl⟩ := rest
    exact ready.copy copied

theorem random (args : Getrandom.Arguments) : Acts (Getrandom.execute args) := by
  have short (n m) : Acts (checkShortCopyFault n m) := by unfold checkShortCopyFault; repeat' parent_packet
  unfold Getrandom.execute
  repeat' first
    | with_reducible exact ParentAction.effect _ (randomEffect (by assumption) (by assumption))
    | with_reducible apply ParentAction.space
    | with_reducible apply access
    | with_reducible apply randomBytes
    | with_reducible apply short
    | (with_reducible apply ParentAction.inspect; intro c h)
    | (unfold Getrandom.Choice.read)
    | parent_packet

end ParentState

theorem parent_random_handler {s : KernelState} {answers r} (mi : MachineInv s) (pk : ParentBssValid s.external)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 318)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentMemory s.external r.kernel := by
  have start := ParentState.start mi pk (pendingSyscall_lookup call).1
  suffices post : ParentState s.external r.kernel from post.memory
  rw [nr] at ran
  apply Walk.returning_noKvm start (fun x => x.free)
    (f := fun a => growingStacks (Getrandom.execute (.decode a))) rfl _ ran
  exact (ParentState.random _).retries (fun h upper => h.grow upper)

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
