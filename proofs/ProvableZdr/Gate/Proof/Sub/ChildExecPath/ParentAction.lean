import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- The handler's successful path carries its kernel property. An attempted
stack extension identifies the actual PID-1 space in the error packet. -/
structure ParentAction (S : KernelData → Prop) {α : Type} (op : SysM α) : Prop where
  ok : Files.WriteActions.KernelKeeps S op
  grew : ∀ {c : Context} {sid start count rem}, S c.kernel →
    op.run c = .error (.input (.grewStack sid start count rem)) → sid = 0

namespace ParentAction
variable {S : KernelData → Prop}

theorem of_noGrowth {α : Type} {op : SysM α} (keep : Files.WriteActions.KernelKeeps S op)
    (quiet : Files.NoGrowth op) : ParentAction S op :=
  ⟨keep,fun _ fail => (quiet _ _ _ _ _ fail).elim⟩

theorem ret {α : Type} (v : α) : ParentAction S (pure v) :=
  of_noGrowth (Files.WriteActions.KernelKeeps.ret _) (Files.NoGrowth.pure _)

theorem stop {α : Type} (err : Stop) (never : ∀ i a n r, err ≠ .input (.grewStack i a n r)) :
    ParentAction S (throw err : SysM α) :=
  of_noGrowth (Files.WriteActions.KernelKeeps.stop _) (fun _ i a n r eq => never i a n r (Except.error.inj eq))

theorem gap {α : Type} (message : String) : ParentAction S (throw (.gap message) : SysM α) :=
  of_noGrowth (Files.WriteActions.KernelKeeps.stop _) (Files.NoGrowth.gap message)

theorem invalid {α : Type} : ParentAction S (throw (.input .invalid) : SysM α) :=
  of_noGrowth (Files.WriteActions.KernelKeeps.stop _) Files.NoGrowth.invalid

theorem bind {α β : Type} {op : SysM α} {f : α → SysM β}
    (first : ParentAction S op) (rest : ∀ x, ParentAction S (f x)) : ParentAction S (op >>= f) := by
  refine ⟨Files.WriteActions.KernelKeeps.seq first.ok (fun x => (rest x).ok),?_⟩
  intro c i a n r h fail
  rcases KWalk.run_bind_error fail with bad | ⟨x,mid,ran,bad⟩
  · exact first.grew h bad
  · exact (rest x).grew (first.ok h ran) bad

theorem branch {α : Type} (p : Prop) [Decidable p] (l r : SysM α)
    (yes : ParentAction S l) (no : ParentAction S r) : ParentAction S (if p then l else r) := by
  split <;> assumption

theorem inspect {α : Type} (f : Context → SysM α) (tail : ∀ c, S c.kernel → ParentAction S (f c)) :
    ParentAction S (get >>= f) := by
  constructor
  · intro c d v h ran
    exact (tail c h).ok h (Transfers.run_get_bind ran)
  · intro c i a n r h fail
    exact (tail c h).grew h (by simpa only [StateT.run_bind,StateT.run_get,pure_bind] using fail)

theorem getState : ParentAction S (get : SysM Context) := of_noGrowth Files.WriteActions.KernelKeeps.getState Files.NoGrowth.get
theorem answer : ParentAction S readAnswer := of_noGrowth Files.WriteActions.KernelKeeps.answer Files.NoGrowth.answer

theorem succeeds (err : Errno) : ParentAction S (readSucceedsOr err) := by
  unfold readSucceedsOr
  refine bind answer (fun a => ?_)
  cases a.succeedsOr? err <;> first | apply ret | exact stop _ (fun _ _ _ _ => nofun)

theorem put {k : KernelData} (held : S k) : ParentAction S (setKernel k) :=
  of_noGrowth (by rintro _ _ _ _ ⟨⟩; exact held) (by rintro _ _ _ _ _ ⟨⟩)

private theorem stack (task : Task) (zero : task.space = ⟨0⟩) (kind : AddressSpace.Access) (addr n : Nat) :
    ParentAction S ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor) task kind addr n) := by
  have report (a n r : Nat) : ParentAction S (throw (.input (.grewStack task.space.val a n r)) : SysM Unit) := by
    refine ⟨Files.WriteActions.KernelKeeps.stop _,?_⟩
    intro c id st ct rem held fail
    cases fail
    exact congrArg AddressSpaceId.val zero
  have remember (list : List (AddressSpaceId × Nat)) : ParentAction S
      (modify fun c : Context => {c with failedGrowths := some list}) := by
    refine of_noGrowth ?_ (by rintro _ _ _ _ _ ⟨⟩)
    rintro c _ _ held ⟨⟩
    exact held
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first
    | with_reducible apply succeeds
    | with_reducible apply getState
    | with_reducible apply ret
    | with_reducible apply report
    | with_reducible apply remember
    | with_reducible apply gap
    | (with_reducible refine bind ?_ (fun _ => ?_))
    | (try dsimp only) <;> split

private theorem accessFor (t : Task) (zero : t.space = ⟨0⟩) (kind : AddressSpace.Access) (addr n : Nat) :
    ParentAction S (checkUserAccessFor t kind addr n) := by
  unfold checkUserAccessFor
  refine bind getState (fun c => ?_)
  split
  · exact stop _ (fun _ _ _ _ => nofun)
  · exact stack t zero kind addr n

theorem access (actor : ∀ {k}, S k → ∀ t, k.currentTask? = some t → t.space = ⟨0⟩)
    (kind : AddressSpace.Access) (addr n : Nat) : ParentAction S (checkUserAccess kind addr n) := by
  unfold checkUserAccess
  refine inspect _ (fun c h => ?_)
  cases found : c.kernel.currentTask? with
  | none => exact ret ()
  | some t => exact accessFor t (actor h t found) kind addr n

theorem string (actor : ∀ {k}, S k → ∀ t, k.currentTask? = some t → t.space = ⟨0⟩)
    (addr n : Nat) : ParentAction S (checkUserString addr n) := by
  unfold checkUserString
  refine inspect _ (fun c h => ?_)
  dsimp only
  cases found : c.kernel.currentTask? with
  | none => exact ret ()
  | some t =>
    have zero := actor h t found
    dsimp only
    repeat' first | with_reducible apply accessFor t zero | with_reducible apply stack t zero | apply ret | split

/-- Each retry grows space zero and starts the same operation with its kernel
property intact. This covers any finite number of successful extensions. -/
theorem retries {α : Type} {op : SysM α} (body : ParentAction S op)
    (grow : ∀ {k a n m}, S k → k.mappingAt? ⟨0⟩ ((a+n)*BackingStore.pageSize) = some m →
      S (StackGrowth.grow k ⟨0⟩ a n m.permissions m.kind)) :
    Files.WriteActions.KernelKeeps S (growingStacks op) := by
  intro c d v held ran
  apply KernelFrame.stack_retries_with (S := S) (Q := fun _ k => S k) held _ _ ran
  · intro mid id start n rem stack saved failed upper
    cases body.grew saved failed
    exact grow saved upper
  · intro mid last val saved ok
    exact body.ok saved ok

end ParentAction
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
