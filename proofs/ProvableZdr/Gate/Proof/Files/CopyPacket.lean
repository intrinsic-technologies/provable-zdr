import ProvableZdr.Gate.Proof.Files.ChildIdentityCall
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- A packet continuation can use the kernel read earlier in the same effect.
Every successful continuation carries the original filesystem, sockets and
file-reference bound to the final kernel. -/
def CopyFrom (origin : KernelData) {α : Type} (act : SysM α) : Prop :=
  ∀ {ctx last val}, CopyFrame origin ctx.kernel → act.run ctx = .ok (val,last) → CopyFrame origin last.kernel

namespace CopyAction
local macro "packet" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact CopyAction.getState
  | with_reducible exact CopyAction.answer
  | with_reducible exact CopyAction.task
  | with_reducible apply CopyAction.ret
  | with_reducible apply CopyAction.stop
  | with_reducible refine CopyAction.seq ?_ (fun _ => ?_)
  | split)

theorem succeeds (err) : CopyAction (readSucceedsOr err) := by unfold readSucceedsOr; repeat' packet

theorem access (access addr count) : CopyAction (checkUserAccess access addr count) := by
  unfold checkUserAccess checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first | with_reducible apply succeeds | (rintro _ _ _ ⟨⟩; exact .refl _) | packet

theorem space : CopyAction getAddressSpace := by unfold getAddressSpace; repeat' packet
theorem process : CopyAction getProcess := by unfold getProcess; repeat' packet

theorem required {α} (r : Recorded α) (fact) : CopyAction (r.require fact) := by
  unfold Recorded.require liftRequire
  repeat' packet

theorem shortFault (count reachable) : CopyAction (checkShortCopyFault count reachable) := by
  unfold checkShortCopyFault
  repeat' packet

end CopyAction

namespace CopyFrom
theorem of_action {k} {α} {act : SysM α} (run : CopyAction act) : CopyFrom k act :=
  fun prior result => prior.trans (run result)

theorem seq {k} {α β} {act : SysM α} {f : α → SysM β}
    (first : CopyFrom k act) (next : ∀ v, CopyFrom k (f v)) : CopyFrom k (act >>= f) := by
  intro ctx last val prior ran
  obtain ⟨v,mid,read,rest⟩ := sysm_bind_ok ran
  exact next v (first prior read) rest

theorem getContext {k} {α} (f : Context → SysM α)
    (next : ∀ ctx, CopyFrame k ctx.kernel → CopyFrom k (f ctx)) : CopyFrom k (get >>= f) :=
  fun {ctx _ _} prior ran => next ctx prior prior (by simpa only [StateT.run_bind,StateT.run_get,pure_bind] using ran)

theorem effect {k} (e : LinuxUser.Syscalls.Effect) (frame : CopyFrame k e.kernel) : CopyFrom k (applyEffect e) := by
  rintro _ _ _ _ ⟨⟩; exact frame

theorem branch {k α} (c : Prop) [Decidable c] (yes no : SysM α) (left : CopyFrom k yes) (right : CopyFrom k no) :
    CopyFrom k (if c then yes else no) := by split <;> assumption

end CopyFrom

private theorem stack_copy {k : KernelData} {id start count stack}
    (mapping : k.mappingAt? id ((start + count) * BackingStore.pageSize) = some stack) :
    CopyFrame k (StackGrowth.grow k id start count stack.permissions stack.kind) := by
  refine ⟨?_,?_,fun old => grow_references old (mapping_file_bound old mapping)⟩
  all_goals unfold StackGrowth.grow; split <;> rfl

theorem CopyAction.growing {α} {body : SysM α} (keeps : CopyAction body) : CopyAction (growingStacks body) := by
  intro ctx next v ran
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
      · rename_i stack mapping
        exact (stack_copy mapping).trans (ih _ _ ran)
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact keeps accepted
    · contradiction

end ProvableZdr.Gate.Proof.Files
