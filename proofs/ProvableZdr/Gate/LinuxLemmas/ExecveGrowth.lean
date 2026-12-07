import ProvableZdr.Gate.LinuxLemmas.Execve

/-!
# The `execve` walk for stack-growth stops (lean-x86)

`growingStacks` retries a call that stops with `.input (.grewStack …)`. Proofs that bound those
stops (`ExecNoGrowth`, `PrefixExitExec`) walk the new `Execve.execute` with `execute_errors`: for a
lone caller, a growth stop comes only from the path check (`checkUserString` of the first argument),
the argument copy (`input`), or `Execve.complete`. Every other step is `Quiet` (`Files.NoGrowth`,
same body): it never stops for a growth.
-/

namespace ProvableZdr.Gate.LinuxLemmas.Execve.Growth
open LinuxUser LinuxUser.Syscalls LinuxUserPrelude LinuxUserProofs

/-! ## Primitive runs -/

private theorem run_bind_ok {α β : Type} {a : SysM α} {f : α → SysM β} {ctx last : Context} {v : β}
    (ran : (a >>= f).run ctx = .ok (v, last)) :
    ∃ x mid, a.run ctx = .ok (x, mid) ∧ (f x).run mid = .ok (v, last) := by
  rw [StateT.run_bind] at ran
  cases first : a.run ctx with
  | error stop => rw [first] at ran; cases ran
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [first] at ran
    exact ⟨x, mid, rfl, ran⟩

private theorem run_getCurrent {ctx last : Context} {tid : Tid}
    (ran : getCurrent.run ctx = .ok (tid, last)) : last = ctx ∧ ctx.kernel.current = some tid := by
  unfold getCurrent at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran <;> cases ran
  exact ⟨rfl, by assumption⟩

private theorem run_getCurrentTask {ctx last : Context} {task : Task}
    (ran : getCurrentTask.run ctx = .ok (task, last)) :
    last = ctx ∧ ctx.kernel.currentTask? = some task := by
  unfold getCurrentTask at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran <;> cases ran
  exact ⟨rfl, by assumption⟩

private theorem run_modifyCurrentTask {f : Task → Task} {ctx last : Context} {v : Unit}
    (ran : (modifyCurrentTask f).run ctx = .ok (v, last)) :
    ∃ tid task, ctx.kernel.current = some tid ∧ ctx.kernel.task? tid = some task ∧
      last.kernel = ctx.kernel.setTask tid (f task) := by
  unfold modifyCurrentTask at ran
  obtain ⟨tid, c1, first, rest1⟩ := run_bind_ok ran
  obtain ⟨eq1, current⟩ := run_getCurrent first
  subst eq1
  obtain ⟨task, c2, second, rest2⟩ := run_bind_ok rest1
  obtain ⟨eq2, found⟩ := run_getCurrentTask second
  subst eq2
  refine ⟨tid, task, current, ?_, ?_⟩
  · simpa only [KernelData.currentTask?, current, Option.bind_some] using found
  · cases rest2
    rfl

/-! ## Steps that only read -/


private theorem run_bind_error {α β : Type} {a : SysM α} {f : α → SysM β} {ctx : Context} {e : Stop}
    (ran : (a >>= f).run ctx = .error e) :
    a.run ctx = .error e ∨ ∃ x mid, a.run ctx = .ok (x, mid) ∧ (f x).run mid = .error e := by
  rw [StateT.run_bind] at ran
  cases first : a.run ctx with
  | error stop => rw [first] at ran; cases ran; exact .inl rfl
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [first] at ran
    exact .inr ⟨x, mid, rfl, ran⟩

/-! ## Steps that never stop for a growth -/

/-- `op` never stops for a stack growth (`Files.NoGrowth`, same body). -/
def Quiet {α : Type} (op : SysM α) : Prop :=
  ∀ ctx sid start count rest, op.run ctx ≠ .error (.input (.grewStack sid start count rest))

namespace Quiet

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β} (first : Quiet a)
    (rest : ∀ x, Quiet (f x)) : Quiet (a >>= f) := by
  intro ctx s1 s2 s3 s4 ran
  rcases run_bind_error ran with bad | ⟨x, mid, _, tail⟩
  · exact first _ _ _ _ _ bad
  · exact rest x _ _ _ _ _ tail

theorem ret {α : Type} (x : α) : Quiet (pure x : SysM α) := fun _ _ _ _ _ h => by cases h

theorem stop {α : Type} (err : Stop) (never : ∀ s1 s2 s3 s4, err ≠ .input (.grewStack s1 s2 s3 s4)) :
    Quiet (throw err : SysM α) :=
  fun _ _ _ _ _ bad => never _ _ _ _ (Except.error.inj bad)

theorem getState : Quiet (get : SysM Context) := fun _ _ _ _ _ h => by cases h

theorem setState (c : Context) : Quiet (set c : SysM Unit) := fun _ _ _ _ _ h => by cases h

theorem modifyState (f : Context → Context) : Quiet (modify f : SysM Unit) :=
  fun _ _ _ _ _ h => by cases h

theorem answer : Quiet readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ _ _ h
  cases answers <;> cases h

theorem branch {α : Type} (c : Prop) [Decidable c] (yes no : SysM α) (left : Quiet yes)
    (right : Quiet no) : Quiet (if c then yes else no) := by
  split <;> assumption

theorem map {α β : Type} {op : SysM α} (f : α → β) (quiet : Quiet op) : Quiet (f <$> op) := by
  intro ctx s1 s2 s3 s4 ran
  rw [StateT.run_map] at ran
  cases inner : op.run ctx with
  | error e => rw [inner] at ran; cases ran; exact quiet _ _ _ _ _ inner
  | ok pair => rw [inner] at ran; cases ran

theorem discard {α : Type} {op : SysM α} (quiet : Quiet op) : Quiet (Functor.discard op) :=
  map (fun _ => ()) quiet

end Quiet

/-- One structural step of a walk that never stops for a growth. -/
local macro "q_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Quiet.getState
  | with_reducible exact Quiet.answer
  | with_reducible exact Quiet.setState _
  | with_reducible exact Quiet.modifyState _
  | with_reducible apply Quiet.ret
  | ((with_reducible refine Quiet.stop _ ?_); intro _ _ _ _ h; cases h)
  | with_reducible refine Quiet.bind ?_ (fun _ => ?_)
  | with_reducible apply Quiet.branch
  | (intro _ _ _ _ _ h; cases h)
  | split)

namespace Quiet

theorem readAnswers (count : Nat) : Quiet (LinuxUser.Syscalls.readAnswers count) := by
  unfold LinuxUser.Syscalls.readAnswers; repeat' q_step

theorem task : Quiet getCurrentTask := by unfold getCurrentTask; repeat' q_step
theorem current : Quiet getCurrent := by unfold getCurrent; repeat' q_step
theorem space : Quiet getAddressSpace := by unfold getAddressSpace; repeat' q_step
theorem process : Quiet getProcess := by unfold getProcess; repeat' q_step
theorem fsContext : Quiet getFsContext := by unfold getFsContext; repeat' q_step

theorem peekAnswer : Quiet peekAnswer? := by unfold peekAnswer?; repeat' q_step
theorem peekError : Quiet peekError? := by
  unfold peekError?
  repeat' first | with_reducible exact peekAnswer | q_step
theorem peekAnswers (count : Nat) : Quiet (LinuxUser.Syscalls.peekAnswers count) := by
  unfold LinuxUser.Syscalls.peekAnswers; repeat' q_step

theorem readIfNext (answer : Answer) : Quiet (LinuxUser.Syscalls.readIfNext answer) := by
  unfold LinuxUser.Syscalls.readIfNext
  repeat' first
    | with_reducible exact peekAnswer
    | with_reducible exact discard Quiet.answer
    | q_step

theorem readLeadingError (takes : Errno → Prop) [DecidablePred takes] (strict : Bool) :
    Quiet (LinuxUser.Syscalls.readLeadingError? takes strict) := by
  unfold LinuxUser.Syscalls.readLeadingError?
  repeat' first
    | with_reducible exact peekError
    | with_reducible exact discard Quiet.answer
    | q_step

theorem liftRequire {α : Type} (x : Except MissingFact α) : Quiet (LinuxUser.Syscalls.liftRequire x) := by
  cases x with
  | ok v => exact Quiet.ret v
  | error fact =>
    exact Quiet.stop _ (fun _ _ _ _ => by unfold MissingFact.stop; split <;> nofun)

theorem require {α : Type} (r : Recorded α) (fact : MissingFact) : Quiet (r.require fact) :=
  liftRequire _

theorem requireThat {α : Type} (r : Recorded α) (covered : α → Bool) (fact : MissingFact) :
    Quiet (r.requireThat covered fact) := liftRequire _

theorem pathAllocation : Quiet Files.CopyPathAllocation.read := by
  unfold Files.CopyPathAllocation.read
  repeat' first
    | with_reducible exact peekError
    | q_step

theorem storageError : Quiet Files.StatResult.readLookupStorageError? := by
  unfold Files.StatResult.readLookupStorageError?
  repeat' first
    | with_reducible exact peekError
    | q_step

theorem reply (result : Files.StatResult.LookupResult) : Quiet result.reply := by
  cases result <;> simp only [Files.StatResult.LookupResult.reply] <;>
    repeat' first
      | with_reducible exact storageError
      | q_step

theorem choice (executable : Loader.Executable) : Quiet (Execve.Choice.read executable) := by
  unfold Execve.Choice.read
  repeat' q_step

theorem interpreterOpenFailure : Quiet readInterpreterOpenFailure := by
  unfold readInterpreterOpenFailure
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.readInterpreterOpenFailure?))))
  repeat' first
    | with_reducible exact peekAnswers _
    | with_reducible exact discard (readAnswers _)
    | q_step

end Quiet

namespace Quiet

theorem modifyTask (g : Task → Task) : Quiet (modifyCurrentTask g) := by
  unfold modifyCurrentTask modifyKernel setKernel
  repeat' first | with_reducible exact current | with_reducible exact task | q_step

end Quiet

/-! ### Steps in `ExceptT` -/

def ExceptQuiet {ε α : Type} (x : ExceptT ε SysM α) : Prop := Quiet x.run

namespace ExceptQuiet

theorem bind {ε α β : Type} {x : ExceptT ε SysM α} {f : α → ExceptT ε SysM β}
    (first : ExceptQuiet x) (rest : ∀ a, ExceptQuiet (f a)) : ExceptQuiet (x >>= f) := by
  unfold ExceptQuiet at *
  rw [ExceptT.run_bind]
  refine Quiet.bind first (fun r => ?_)
  cases r with
  | ok a => exact rest a
  | error e => exact Quiet.ret _

theorem ret {ε α : Type} (a : α) : ExceptQuiet (pure a : ExceptT ε SysM α) := Quiet.ret _

theorem fail {ε α : Type} (e : ε) : ExceptQuiet (throw e : ExceptT ε SysM α) := Quiet.ret _

theorem lift {ε α : Type} {op : SysM α} (reads : Quiet op) :
    ExceptQuiet (liftM op : ExceptT ε SysM α) := Quiet.map Except.ok reads

theorem mk {ε α : Type} {op : SysM (Except ε α)} (reads : Quiet op) :
    ExceptQuiet (ExceptT.mk op) := reads

theorem branch {ε α : Type} (c : Prop) [Decidable c] (yes no : ExceptT ε SysM α)
    (left : ExceptQuiet yes) (right : ExceptQuiet no) : ExceptQuiet (if c then yes else no) := by
  split <;> assumption

theorem share {ε α γ β : Type} {v : β → ExceptT ε SysM γ}
    {b : (β → ExceptT ε SysM γ) → ExceptT ε SysM α} (each : ∀ y, ExceptQuiet (v y))
    (body : ∀ j, (∀ y, ExceptQuiet (j y)) → ExceptQuiet (b j)) : ExceptQuiet (b v) := by
  intro ctx s1 s2 s3 s4
  exact body v each ctx s1 s2 s3 s4

end ExceptQuiet

/-- One structural step of a walk in `ExceptT` that never stops for a growth. -/
local macro "exq_step" : tactic => `(tactic| first
  | execve_jp
  | execve_let
  | with_reducible apply ExceptQuiet.ret
  | with_reducible apply ExceptQuiet.fail
  | with_reducible exact ExceptQuiet.lift Quiet.getState
  | with_reducible exact ExceptQuiet.lift Quiet.space
  | with_reducible exact ExceptQuiet.lift Quiet.task
  | with_reducible exact ExceptQuiet.lift Quiet.fsContext
  | with_reducible exact ExceptQuiet.lift (Quiet.readIfNext _)
  | with_reducible exact ExceptQuiet.lift (Quiet.readLeadingError ..)
  | ((with_reducible refine ExceptQuiet.lift (Quiet.stop _ ?_)); intro _ _ _ _ h; cases h)
  | with_reducible exact ExceptQuiet.lift (Quiet.ret _)
  | with_reducible exact ExceptQuiet.lift (Quiet.map _ (Quiet.readLeadingError ..))
  | with_reducible exact ExceptQuiet.mk (Quiet.map _ (Quiet.reply _))
  | with_reducible exact ExceptQuiet.mk (Quiet.reply _)
  | with_reducible exact ExceptQuiet.mk (Quiet.bind (Quiet.reply _) (fun _ => Quiet.ret _))
  | with_reducible apply ExceptQuiet.branch
  | with_reducible refine ExceptQuiet.bind ?_ (fun _ => ?_)
  | (try dsimp (config := { zeta := false }) only) <;> split)

theorem except_readLeadingErrno (errors : Errno → Bool) :
    Quiet ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.readLeadingErrno?)
      errors) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.readLeadingErrno?))))
  repeat' first
    | with_reducible exact Quiet.readLeadingError ..
    | q_step

theorem except_refuseBefore {α : Type} (failure : Loader.Failure) (pending : Option Errno) :
    ExceptQuiet ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.refuseBefore)
      (α := α) failure pending) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.refuseBefore))))
  repeat' exq_step

set_option maxHeartbeats 3200000 in
theorem except_openExecutable (path : List UInt8) (interpreter : Option (Option Errno)) :
    ExceptQuiet (openExecutable path interpreter) := by
  unfold openExecutable
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve
      `LinuxUser.Syscalls.Execve.openExecutable))))
  repeat' first
    | with_reducible exact ExceptQuiet.lift (except_readLeadingErrno _)
    | with_reducible exact except_refuseBefore ..
    | exq_step


theorem quiet_openExecutable (path : List UInt8) (interpreter : Option (Option Errno)) :
    Quiet (openExecutable path interpreter).run :=
  except_openExecutable path interpreter

/-! ## The walk of `Execve.execute` for growth stops -/

/-- From any state with kernel `k`, a growth stop of `op` satisfies `G`. -/
def Errs (k : KernelData) (G : Nat → Nat → Nat → Nat → Prop) (op : SysM Outcome) : Prop :=
  ∀ {ctx s1 s2 s3 s4}, ctx.kernel = k → op.run ctx = .error (.input (.grewStack s1 s2 s3 s4)) →
    G s1 s2 s3 s4

namespace Errs

variable {k : KernelData} {G : Nat → Nat → Nat → Nat → Prop}

/-- A read whose growth stops from `k` satisfy `G`. -/
theorem step_bind {α : Type} {a : SysM α} {f : α → SysM Outcome} (reads : Reads a)
    (grows : ∀ {c s1 s2 s3 s4}, c.kernel = k → a.run c = .error (.input (.grewStack s1 s2 s3 s4)) →
      G s1 s2 s3 s4)
    (rest : ∀ v, Errs k G (f v)) : Errs k G (a >>= f) := by
  intro ctx s1 s2 s3 s4 held ran
  rcases run_bind_error ran with bad | ⟨x, mid, first, tail⟩
  · exact grows held bad
  · exact rest x ((reads first).trans held) tail

theorem quiet_bind {α : Type} {a : SysM α} {f : α → SysM Outcome} (reads : Reads a)
    (quiet : Quiet a) (rest : ∀ v, Errs k G (f v)) : Errs k G (a >>= f) :=
  step_bind reads (fun _ bad => (quiet _ _ _ _ _ bad).elim) rest

theorem getContext (f : Context → SysM Outcome) (rest : ∀ c, c.kernel = k → Errs k G (f c)) :
    Errs k G (get >>= f) := by
  intro ctx s1 s2 s3 s4 held ran
  rcases run_bind_error ran with bad | ⟨x, mid, left, right⟩
  · cases bad
  · cases left
    exact rest _ held held right

theorem ret (out : Outcome) : Errs k G (pure out) := by
  intro _ _ _ _ _ _ h; cases h

theorem stop (err : Stop) (never : ∀ s1 s2 s3 s4, err ≠ .input (.grewStack s1 s2 s3 s4)) :
    Errs k G (throw err) := by
  intro _ _ _ _ _ _ bad
  exact (never _ _ _ _ (Except.error.inj bad)).elim

theorem stop_bind {α : Type} (err : Stop) (never : ∀ s1 s2 s3 s4, err ≠ .input (.grewStack s1 s2 s3 s4))
    (f : α → SysM Outcome) : Errs k G ((throw err : SysM α) >>= f) := by
  intro _ _ _ _ _ _ ran
  rcases run_bind_error ran with bad | ⟨_, _, bad, _⟩
  · exact (never _ _ _ _ (Except.error.inj bad)).elim
  · cases bad

theorem branch (c : Prop) [Decidable c] (yes no : SysM Outcome) (left : c → Errs k G yes)
    (right : ¬ c → Errs k G no) : Errs k G (if c then yes else no) := by
  split
  · exact left ‹_›
  · exact right ‹_›

theorem flag_possible {t : Task} (flag : t.credentials.processLimitFlag = .possible)
    {yes no : SysM Outcome} (left : Errs k G yes) :
    Errs k G (if (t.credentials.processLimitFlag == .possible) = true then yes else no) := by
  have holds : (t.credentials.processLimitFlag == .possible) = true := by rw [flag]; decide
  intro ctx s1 s2 s3 s4 held ran
  rw [if_pos holds] at ran
  exact left held ran

theorem flag_clear {t : Task} (flag : t.credentials.processLimitFlag = .clear)
    {yes no : SysM Outcome} (right : Errs k G no) :
    Errs k G (if (t.credentials.processLimitFlag == .possible) = true then yes else no) := by
  have fails : ¬ (t.credentials.processLimitFlag == .possible) = true := by rw [flag]; decide
  intro ctx s1 s2 s3 s4 held ran
  rw [if_neg fails] at ran
  exact right held ran

theorem task_at {known : Task} {f : Task → SysM Outcome} (held : k.currentTask? = some known)
    (rest : Errs k G (f known)) : Errs k G (getCurrentTask >>= f) := by
  intro ctx s1 s2 s3 s4 allowed ran
  rcases run_bind_error ran with bad | ⟨v, mid, first, tail⟩
  · exact (Quiet.task _ _ _ _ _ bad).elim
  · obtain ⟨same, found⟩ := run_getCurrentTask first
    rw [allowed] at found
    obtain rfl : known = v := Option.some.inj (held.symm.trans found)
    exact rest (by rw [same]; exact allowed) tail

theorem current_at {known : Tid} {f : Tid → SysM Outcome} (held : k.current = some known)
    (rest : Errs k G (f known)) : Errs k G (getCurrent >>= f) := by
  intro ctx s1 s2 s3 s4 allowed ran
  rcases run_bind_error ran with bad | ⟨v, mid, first, tail⟩
  · exact (Quiet.current _ _ _ _ _ bad).elim
  · obtain ⟨same, found⟩ := run_getCurrent first
    rw [allowed] at found
    obtain rfl : known = v := Option.some.inj (held.symm.trans found)
    exact rest (by rw [same]; exact allowed) tail

theorem modify {tid : Tid} {old : Task} {g : Task → Task} {f : Unit → SysM Outcome}
    (current : k.current = some tid) (found : k.task? tid = some old)
    (rest : ∀ v, Errs (k.setTask tid (g old)) G (f v)) : Errs k G (modifyCurrentTask g >>= f) := by
  intro ctx s1 s2 s3 s4 allowed ran
  rcases run_bind_error ran with bad | ⟨v, mid, first, tail⟩
  · exact (Quiet.modifyTask g _ _ _ _ _ bad).elim
  · obtain ⟨tid', task', current', found', kernel'⟩ := run_modifyCurrentTask first
    rw [allowed] at current' found' kernel'
    obtain rfl : tid = tid' := Option.some.inj (current.symm.trans current')
    obtain rfl : old = task' := Option.some.inj (found.symm.trans found')
    exact rest v kernel' tail

theorem clearLimit {tid : Tid} {old : Task} {f : Unit → SysM Outcome}
    (current : k.current = some tid) (found : k.task? tid = some old)
    (rest : ∀ v, Errs (k.setTask tid (limitCleared old)) G (f v)) :
    Errs k G
      (modifyCurrentTask (fun task => { task with credentials.processLimitFlag := .clear }) >>= f) :=
  modify current found rest

theorem refresh {tid : Tid} {old : Task} {f : Unit → SysM Outcome}
    (current : k.current = some tid) (found : k.task? tid = some old)
    (rest : ∀ v, Errs (k.setTask tid (Rseq.scheduleRefresh (limitCleared old))) G (f v)) :
    Errs (k.setTask tid (limitCleared old)) G (modifyCurrentTask Rseq.scheduleRefresh >>= f) := by
  have current' : (k.setTask tid (limitCleared old)).current = some tid := current
  have found' : (k.setTask tid (limitCleared old)).task? tid = some (limitCleared old) := by
    rw [task?_setTask, if_pos rfl]
  intro ctx s1 s2 s3 s4 held ran
  refine modify current' found' (fun v => ?_) held ran
  intro ctx' s1' s2' s3' s4' held' ran'
  rw [setTask_setTask_of_present found] at held'
  exact rest v held' ran'

theorem refuse_at (failure : Loader.Failure) : Errs k G (refuse failure) := by
  intro ctx s1 s2 s3 s4 held ran
  cases failure <;> cases ran

theorem share {β : Type} {v : β → SysM Outcome} {b : (β → SysM Outcome) → SysM Outcome}
    (each : ∀ y, Errs k G (v y)) (body : ∀ j, (∀ y, Errs k G (j y)) → Errs k G (b j)) :
    Errs k G (b v) := by
  intro ctx s1 s2 s3 s4 held ran
  exact body v each held ran

theorem share2 {β δ : Type} {v : β → δ → SysM Outcome}
    {b : (β → δ → SysM Outcome) → SysM Outcome} (each : ∀ y z, Errs k G (v y z))
    (body : ∀ j, (∀ y z, Errs k G (j y z)) → Errs k G (b j)) : Errs k G (b v) := by
  intro ctx s1 s2 s3 s4 held ran
  exact body v each held ran

end Errs

set_option maxHeartbeats 8000000 in
/-- A lone caller's `execve` stops for a stack growth only in the path check (`path`), in the
argument copy (`args`, from `k`, or from the cleared row when the RLIMIT_NPROC flag was `.possible`),
or in `Execve.complete` from the refreshed row (`leaf`). -/
theorem execute_errors {k : KernelData} {tid : Tid} {task : Task}
    {G : Nat → Nat → Nat → Nat → Prop}
    {raw : RawArguments} (current : k.current = some tid) (found : k.task? tid = some task)
    (alone : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true)
    (path : ∀ n {c s1 s2 s3 s4}, c.kernel = k →
      (checkUserString raw.arg1.toNat n).run c = .error (.input (.grewStack s1 s2 s3 s4)) →
      G s1 s2 s3 s4)
    (args : ∀ p l m {c s1 s2 s3 s4},
      (c.kernel = k ∨ c.kernel = k.setTask tid (limitCleared task)) →
      (input p raw.arg2.toNat raw.arg3.toNat l m).run.run c = .error (.input (.grewStack s1 s2 s3 s4)) →
      G s1 s2 s3 s4)
    (leaf : ∀ work, Errs (k.setTask tid (Rseq.scheduleRefresh (limitCleared task))) G
      (Execve.complete work)) :
    Errs k G (Execve.execute raw) := by
  have task0 : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  cases flagEq : task.credentials.processLimitFlag with
  | possible =>
    have possible := flagEq
    have taskL : (k.setTask tid (limitCleared task)).currentTask? = some (limitCleared task) := by
      show (k.setTask tid (limitCleared task)).current.bind
        (k.setTask tid (limitCleared task)).task? = _
      rw [show (k.setTask tid (limitCleared task)).current = some tid from current, Option.bind_some,
        task?_setTask, if_pos rfl]
    have current1 : (k.setTask tid (Rseq.scheduleRefresh (limitCleared task))).current = some tid :=
      current
    unfold Execve.execute
    repeat' first
      | with_reducible apply Errs.ret
      | ((with_reducible refine Errs.stop _ ?_); intro _ _ _ _ h; cases h)
      | ((with_reducible refine Errs.stop_bind _ ?_ _); intro _ _ _ _ h; cases h)
      | with_reducible exact leaf _
      | execve_jp
      | with_reducible refine Errs.flag_possible possible ?_
      | execve_let
      | with_reducible exact Errs.refuse_at _
      | with_reducible refine Errs.task_at task0 ?_
      | with_reducible refine Errs.task_at taskL ?_
      | with_reducible refine Errs.current_at current1 ?_
      | with_reducible refine Errs.clearLimit current found (fun _ => ?_)
      | with_reducible refine Errs.refresh current found (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind Reads.peekError Quiet.peekError (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind Reads.pathAllocation Quiet.pathAllocation (fun _ => ?_)
      | with_reducible refine Errs.step_bind (Reads.checkUserString ..) (path _) (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind Reads.space Quiet.space (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind Reads.process Quiet.process (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind (Reads.require ..) (Quiet.require ..) (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind (Reads.ret _) (Quiet.ret _) (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind (reads_openExecutable _ _) (quiet_openExecutable _ _) (fun _ => ?_)
      | with_reducible refine Errs.step_bind (reads_input ..) (fun held ran => args _ _ _ (.inr held) ran) (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind (Reads.discard (Reads.requireThat ..)) (Quiet.discard (Quiet.requireThat ..)) (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind (Reads.readIfNext _) (Quiet.readIfNext _) (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind Reads.interpreterOpenFailure Quiet.interpreterOpenFailure (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind (Reads.choice _) (Quiet.choice _) (fun _ => ?_)
      | with_reducible refine Errs.getContext _ (fun _ kernelHeld => ?_)
      | with_reducible refine Errs.branch _ _ _ (fun _ => ?_) (fun hasPeers => ?_)
      | (try dsimp (config := { zeta := false }) only) <;> split
    all_goals first
      | (rw [← kernelHeld] at alone; exact (hasPeers alone).elim)
      | skip
  | clear =>
    have clear := flagEq
    have notPossible : task.credentials.processLimitFlag ≠ .possible := by rw [flagEq]; decide
    rw [limitCleared_of_ne notPossible] at leaf
    have current1 : (k.setTask tid (Rseq.scheduleRefresh task)).current = some tid := current
    unfold Execve.execute
    repeat' first
      | with_reducible apply Errs.ret
      | ((with_reducible refine Errs.stop _ ?_); intro _ _ _ _ h; cases h)
      | ((with_reducible refine Errs.stop_bind _ ?_ _); intro _ _ _ _ h; cases h)
      | with_reducible exact leaf _
      | execve_jp
      | with_reducible refine Errs.flag_clear clear ?_
      | execve_let
      | with_reducible exact Errs.refuse_at _
      | with_reducible refine Errs.task_at task0 ?_
      | with_reducible refine Errs.current_at current1 ?_
      | with_reducible refine Errs.modify current found (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind Reads.peekError Quiet.peekError (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind Reads.pathAllocation Quiet.pathAllocation (fun _ => ?_)
      | with_reducible refine Errs.step_bind (Reads.checkUserString ..) (path _) (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind Reads.space Quiet.space (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind Reads.process Quiet.process (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind (Reads.require ..) (Quiet.require ..) (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind (Reads.ret _) (Quiet.ret _) (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind (reads_openExecutable _ _) (quiet_openExecutable _ _) (fun _ => ?_)
      | with_reducible refine Errs.step_bind (reads_input ..) (fun held ran => args _ _ _ (.inl held) ran) (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind (Reads.discard (Reads.requireThat ..)) (Quiet.discard (Quiet.requireThat ..)) (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind (Reads.readIfNext _) (Quiet.readIfNext _) (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind Reads.interpreterOpenFailure Quiet.interpreterOpenFailure (fun _ => ?_)
      | with_reducible refine Errs.quiet_bind (Reads.choice _) (Quiet.choice _) (fun _ => ?_)
      | with_reducible refine Errs.getContext _ (fun _ kernelHeld => ?_)
      | with_reducible refine Errs.branch _ _ _ (fun _ => ?_) (fun hasPeers => ?_)
      | (try dsimp (config := { zeta := false }) only) <;> split
    all_goals first
      | (rw [← kernelHeld] at alone; exact (hasPeers alone).elim)
      | skip

end ProvableZdr.Gate.LinuxLemmas.Execve.Growth
