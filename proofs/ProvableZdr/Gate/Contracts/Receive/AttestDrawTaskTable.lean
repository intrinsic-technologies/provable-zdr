import Lean
import ProvableZdr.Gate.Proof.Files.Dispatch
import ProvableZdr.Gate.Contracts.Sink.WaitCopy

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

private def KeepsTasks {α : Type} (k : KernelData) (body : SysM α) : Prop :=
  ∀ ctx v after, ctx.kernel.tasks = k.tasks → body.run ctx = .ok (v,after) → after.kernel.tasks = k.tasks

namespace DrawTasks
private theorem bind {α β} {k : KernelData} {a : SysM α} {f : α → SysM β}
    (first : KeepsTasks k a) (rest : ∀ x, KeepsTasks k (f x)) : KeepsTasks k (a >>= f) := by
  intro ctx y last same accepted
  rw [StateT.run_bind] at accepted
  cases h : a.run ctx with
  | error stop => rw [h] at accepted; contradiction
  | ok pair =>
    obtain ⟨x,mid⟩ := pair
    rw [h] at accepted
    exact rest x _ _ _ (first _ _ _ same h) accepted

private theorem get {α} {k : KernelData} {f : Context → SysM α}
    (rest : ∀ ctx, ctx.kernel.tasks = k.tasks → KeepsTasks k (f ctx)) :
    KeepsTasks k ((getThe Context) >>= f) := by
  intro ctx value after same run
  exact rest ctx same _ _ _ same run

private theorem ret {α} (k : KernelData) (a : α) : KeepsTasks k (pure a) := by
  intro ctx a' after same h
  cases h
  exact same

private theorem stop {α} (k : KernelData) (e : Stop) : KeepsTasks k (throw e : SysM α) := by
  rintro _ _ _ _ ⟨⟩

private theorem set {k next : KernelData} (h : next.tasks = k.tasks) :
    KeepsTasks k (setKernel next) := by
  rintro _ _ _ _ ⟨⟩
  exact h

private theorem stop_bind {α β} (k : KernelData) (e : Stop) (tail : α → SysM β) :
    KeepsTasks k (throw e >>= tail) := by
  rintro _ _ _ _ ⟨⟩

private theorem reply (k : KernelData) : KeepsTasks k readAnswer := by
  rintro ⟨_,a,_,_,_⟩ _ _ same h
  cases a <;> cases h <;> exact same

private theorem succeeds (k : KernelData) (err : Errno) : KeepsTasks k (readSucceedsOr err) := by
  unfold readSucceedsOr
  apply bind (reply k)
  intro answer
  split <;> first | apply ret | apply stop

private theorem access (k : KernelData) (a : AddressSpace.Access) (address count : Nat) :
    KeepsTasks k (checkUserAccess a address count) := by
  unfold checkUserAccess
  apply get
  intro ctx _
  split <;> try apply ret
  rename_i t _
  unfold checkUserAccessFor
  apply get
  intro context _
  split
  · apply stop_bind
  · change KeepsTasks k (do
      let context ← getThe Context
      let kernel := context.kernel
      let some space := kernel.space? t.space | return ()
      if space.accessiblePrefix kernel.backing a address count == count then return ()
      let .grows start pages _ _ := StackGrowth.accessOutcome kernel t.space
        ((kernel.limits? t).getD {}) a address count | return ()
      let some failed := context.failedGrowths | throw (.gap StackGrowth.copyGapReason)
      let stack := (t.space,start + pages)
      if failed.contains stack then return ()
      if ← readSucceedsOr Errno.EFAULT then
        throw (.input (.grewStack t.space.val start pages (← getThe Context).answers.length))
      modify fun c => {c with failedGrowths := some (stack :: failed)})
    apply get; intro c _
    try dsimp only
    split <;> try exact ret k ()
    split
    · exact ret k ()
    split <;> try exact ret k ()
    split <;> try apply stop
    try dsimp only
    split
    · exact ret k ()
    apply bind (succeeds k _)
    intro flag
    split
    · apply get; intro c _; apply stop_bind
    · rintro _ _ _ same ⟨⟩; exact same

private theorem space (k : KernelData) : KeepsTasks k getAddressSpace := by
  unfold getAddressSpace
  apply get; intro c _
  split <;> first | apply ret | apply stop

private theorem short_copy (k : KernelData) (count reached : Nat) :
    KeepsTasks k (checkShortCopyFault count reached) := by
  unfold checkShortCopyFault
  split
  · apply bind (reply k); intro answer
    cases answer <;> dsimp only <;> try apply stop
    split <;> first | apply stop | apply ret
  · apply ret


local macro "drawReadBytes" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Getrandom `LinuxUser.Syscalls.Getrandom.readBytes)
local macro "unfoldDrawReadBytes" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Getrandom `LinuxUser.Syscalls.Getrandom.readBytes)
  `(tactic| unfold $n:ident)

private theorem map {α β} {k : KernelData} (xs : List α) (f : α → SysM β)
    (frame : ∀ x, KeepsTasks k (f x)) : KeepsTasks k (xs.mapM f) := by
  induction xs with
  | nil => exact ret k []
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact bind (frame x) (fun _ => bind ih (fun _ => ret _ _))

private theorem answers (k : KernelData) (n : Nat) : KeepsTasks k (readAnswers n) := by
  unfold readAnswers
  apply get; intro ctx same
  try dsimp +zetaHave only
  split
  all_goals first | apply stop_bind | apply stop | (rintro _ _ _ _ ⟨⟩; exact same)

private theorem read_bytes (k : KernelData) (n : Nat) : KeepsTasks k (drawReadBytes n) := by
  unfoldDrawReadBytes
  apply bind (answers k n); intro items
  apply map; intro a
  cases a <;> dsimp +zetaHave only <;> try apply stop
  split <;> first | apply stop_bind | apply ret

private theorem copied {k : KernelData} {args : Getrandom.Arguments} {bs out}
    (ok : Getrandom.complete k args bs = some out) : out.kernel.tasks = k.tasks := by
  unfold Getrandom.complete at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨_,_,rest⟩ := ok
  split at rest <;> simp only [Option.bind_eq_some_iff,Option.some.injEq] at rest
  · obtain ⟨_,_,rfl⟩ := rest
    split <;> rfl
  · obtain ⟨after,copy,rfl⟩ := rest
    have fields := ProvableZdr.Gate.Contracts.Sink.copy_tables copy
    have same := congrArg (fun x => x.2.1) fields
    split at same <;> exact same

private theorem choice (k : KernelData) (ready : Bool) (args : Getrandom.Arguments) :
    KeepsTasks k (Getrandom.Choice.read ready args) := by
  unfold Getrandom.Choice.read
  apply bind (reply k); intro a
  cases a <;> dsimp +zetaHave only <;> try apply stop
  all_goals split <;> first | apply ret | apply stop | apply stop_bind

/-- The wait for the generator comes first (`Choice.read`); a copy then installs the
kernel of `Getrandom.complete` through `applyEffect`. -/
private theorem execute (k : KernelData) (args : Getrandom.Arguments) : KeepsTasks k (Getrandom.execute args) := by
  unfold Getrandom.execute
  split <;> try apply ret
  apply get; intro ctx old
  try dsimp +zetaHave only
  apply bind (choice k _ _); intro c
  cases c <;> dsimp +zetaHave only
  · apply ret
  · repeat' first
      | (rename_i effect ok; (try unfold applyEffect); exact bind (set ((copied ok).trans old)) (fun _ => ret _ _))
      | apply stop
      | apply stop_bind
      | apply ret
      | (apply bind (access k _ _ _); intro _)
      | (apply bind (read_bytes k _); intro _)
      | (apply bind (space k); intro _)
      | (apply bind (short_copy k _ _); intro _)
      | split

private theorem grown (k : KernelData) {α} {body : SysM α} (handler : KeepsTasks k body) :
    KeepsTasks k (growingStacks body) := by
  intro ctx value after same ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran
  generalize answersEq : ctx.answers = answers at ran
  rw [stateEq] at same
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · apply ih _ _ _ ran
        unfold StackGrowth.grow
        split <;> exact same
      · contradiction
    · rename_i returned mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact handler _ returned mid same ok
    · contradiction

end DrawTasks

/-- The syscall can copy any accepted entropy prefix, fault, or retry after
stack growth. Its handler and the driver sweep preserve the pending task's
original saved entry and signal flags. -/
theorem attest_getrandom_handler_tasks {k raw answers cpu out}
    (ran : Syscalls.execute k 318 raw answers cpu = .ok out) : out.kernel.tasks = k.tasks := by
  have lookup : catalog.lookup 318 = some (Handler.returning fun r =>
      growingStacks (Getrandom.execute (Getrandom.Arguments.decode r))) := rfl
  obtain ⟨_,mid,_,_,body,_,release,kernel⟩ := Files.dispatch_return lookup ran
  rw [kernel]
  exact (Files.driver_tasks release).trans (DrawTasks.grown k (DrawTasks.execute k _) _ _ mid rfl body)

/-- If the handler finishes with a pending call for the selected task, both its
task record and its syscall entry are the ones it started with. -/
theorem attest_getrandom_pending_eq {k raw answers cpu out tid}
    (ran : Syscalls.execute k 318 raw answers cpu = .ok out)
    (before : KernelData.PendingSyscall k tid) (after : KernelData.PendingSyscall out.kernel tid) :
    after.task = before.task ∧ after.entry = before.entry := by
  have old : k.task? tid = some before.task := Option.get_mem before.present
  have new : out.kernel.task? tid = some after.task := Option.get_mem after.present
  have tables := attest_getrandom_handler_tasks ran
  rw [show out.kernel.task? tid = k.task? tid by simp only [KernelData.task?,tables],old] at new
  have task := (Option.some.inj new).symm
  refine ⟨task,Option.some.inj ?_⟩
  exact (Option.some_get after.pending).trans ((congrArg (fun t : Task => t.phase.syscallEntry?) task).trans
    (Option.some_get before.pending).symm)

end ProvableZdr.Gate.Proof.Receive
