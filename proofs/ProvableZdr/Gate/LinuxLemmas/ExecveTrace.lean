import ProvableZdr.Gate.LinuxLemmas.Execve

/-!
# The `execve` walk with the event log (lean-x86)

`LinuxLemmas.Execve.execute_walk` follows the kernel through a lone caller's `execve`. Proofs about the
event log or the whole context (`EvExec`, `FatalExec`, `ChildAssembly.Execve`, `PrefixExitExec`) need
the same walk at the level of contexts: `Calm` is `Reads` that also keeps the event log, and
`execute_trace` is `execute_walk` for `OutcomesC`, whose states carry the kernel and the log.
`execute_cases` states the result as a case split. The proofs are those of `LinuxLemmas.Execve`, with
`calmView` (kernel and log) in place of the kernel.
-/

namespace ProvableZdr.Gate.LinuxLemmas.Execve.Trace
open LinuxUser LinuxUser.Syscalls LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.LinuxLemmas.Execve (limitCleared openExecutable input refuse readInterpreterOpenFailure)

/-- The part of a context that a read keeps: the kernel and the event log. -/
abbrev calmView (c : Context) : KernelData × List Event := (c.kernel, c.events)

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
      last.kernel = ctx.kernel.setTask tid (f task) ∧ last.events = ctx.events := by
  unfold modifyCurrentTask at ran
  obtain ⟨tid, c1, first, rest1⟩ := run_bind_ok ran
  obtain ⟨eq1, current⟩ := run_getCurrent first
  subst eq1
  obtain ⟨task, c2, second, rest2⟩ := run_bind_ok rest1
  obtain ⟨eq2, found⟩ := run_getCurrentTask second
  subst eq2
  refine ⟨tid, task, current, ?_, ?_, ?_⟩
  · simpa only [KernelData.currentTask?, current, Option.bind_some] using found
  · cases rest2
    rfl
  · cases rest2
    rfl

/-! ## Steps that only read -/


def Calm {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last value}, op.run ctx = .ok (value, last) → calmView last = calmView ctx

namespace Calm

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β} (first : Calm a)
    (rest : ∀ x, Calm (f x)) : Calm (a >>= f) := by
  intro ctx last value ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact (rest x right).trans (first left)

theorem ret {α : Type} (x : α) : Calm (pure x : SysM α) := by
  rintro _ _ _ ⟨⟩; rfl

theorem stop {α : Type} (err : Stop) : Calm (throw err : SysM α) := by
  rintro _ _ _ ⟨⟩

theorem getState : Calm (get : SysM Context) := by
  rintro _ _ _ ⟨⟩; rfl

theorem answer : Calm readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ ran
  cases answers <;> cases ran; rfl

theorem branch {α : Type} (c : Prop) [Decidable c] (yes no : SysM α) (left : Calm yes)
    (right : Calm no) : Calm (if c then yes else no) := by
  split <;> assumption

theorem map {α β : Type} {op : SysM α} (f : α → β) (reads : Calm op) : Calm (f <$> op) := by
  intro ctx last value ran
  rw [StateT.run_map] at ran
  cases inner : op.run ctx with
  | error stop => rw [inner] at ran; cases ran
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [inner] at ran
    cases ran
    exact reads inner

theorem discard {α : Type} {op : SysM α} (reads : Calm op) : Calm (Functor.discard op) :=
  map (fun _ => ()) reads

end Calm

/-- One structural step of a walk that only reads. -/
local macro "cm_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Calm.getState
  | with_reducible exact Calm.answer
  | with_reducible apply Calm.ret
  | with_reducible apply Calm.stop
  | with_reducible refine Calm.bind ?_ (fun _ => ?_)
  | with_reducible apply Calm.branch
  | (rintro _ _ _ ⟨⟩; rfl)
  | split)

namespace Calm

theorem task : Calm getCurrentTask := by unfold getCurrentTask; repeat' cm_step
theorem space : Calm getAddressSpace := by unfold getAddressSpace; repeat' cm_step
theorem process : Calm getProcess := by unfold getProcess; repeat' cm_step
theorem fsContext : Calm getFsContext := by unfold getFsContext; repeat' cm_step

theorem peekAnswer : Calm peekAnswer? := by unfold peekAnswer?; repeat' cm_step
theorem peekError : Calm peekError? := by
  unfold peekError?
  repeat' first | with_reducible exact peekAnswer | cm_step
theorem peekAnswers (count : Nat) : Calm (LinuxUser.Syscalls.peekAnswers count) := by
  unfold LinuxUser.Syscalls.peekAnswers; repeat' cm_step

/-- A step that reads the state and then runs from it only reads if each continuation, run from the
state it read, keeps the kernel. -/
theorem get_bind {α : Type} {f : Context → SysM α}
    (rest : ∀ c {last value}, (f c).run c = .ok (value, last) → calmView last = calmView c) :
    Calm (get >>= f) := by
  intro ctx last value ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  cases left
  exact rest _ right

theorem readAnswers (count : Nat) : Calm (LinuxUser.Syscalls.readAnswers count) := by
  unfold LinuxUser.Syscalls.readAnswers
  refine get_bind (fun c last value ran => ?_)
  dsimp only at ran
  split at ran
  · first
      | cases ran
      | (obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad)
  · first
      | (cases ran; rfl)
      | (obtain ⟨_, _, setRun, ran⟩ := run_bind_ok ran
         obtain ⟨_, _, setRun', ran⟩ := run_bind_ok ran
         cases setRun; cases setRun'; cases ran; rfl)

theorem readIfNext (answer : Answer) : Calm (LinuxUser.Syscalls.readIfNext answer) := by
  unfold LinuxUser.Syscalls.readIfNext
  repeat' first
    | with_reducible exact peekAnswer
    | with_reducible exact discard Calm.answer
    | cm_step

theorem succeeds (err : Errno) : Calm (readSucceedsOr err) := by
  unfold readSucceedsOr; repeat' cm_step

theorem readLeadingError (takes : Errno → Prop) [DecidablePred takes] (strict : Bool) :
    Calm (LinuxUser.Syscalls.readLeadingError? takes strict) := by
  unfold LinuxUser.Syscalls.readLeadingError?
  repeat' first
    | with_reducible exact peekError
    | with_reducible exact discard Calm.answer
    | cm_step

theorem liftRequire {α : Type} (x : Except MissingFact α) : Calm (LinuxUser.Syscalls.liftRequire x) := by
  cases x with
  | ok v => exact Calm.ret v
  | error fact => exact Calm.stop _

theorem require {α : Type} (r : Recorded α) (fact : MissingFact) : Calm (r.require fact) :=
  liftRequire _

theorem requireThat {α : Type} (r : Recorded α) (covered : α → Bool) (fact : MissingFact) :
    Calm (r.requireThat covered fact) := liftRequire _

theorem pathAllocation : Calm Files.CopyPathAllocation.read := by
  unfold Files.CopyPathAllocation.read
  repeat' first
    | with_reducible exact peekError
    | cm_step

theorem access (a : AddressSpace.Access) (addr count : Nat) :
    Calm (checkUserAccess a addr count) := by
  unfold checkUserAccess checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first
    | with_reducible apply succeeds
    | cm_step

theorem checkUserString (address length : Nat) :
    Calm (LinuxUser.Syscalls.checkUserString address length) := by
  unfold LinuxUser.Syscalls.checkUserString checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first
    | with_reducible apply succeeds
    | cm_step

theorem storageError : Calm Files.StatResult.readLookupStorageError? := by
  unfold Files.StatResult.readLookupStorageError?
  repeat' first
    | with_reducible exact peekError
    | cm_step

theorem reply (result : Files.StatResult.LookupResult) : Calm result.reply := by
  cases result <;> simp only [Files.StatResult.LookupResult.reply] <;>
    repeat' first
      | with_reducible exact storageError
      | cm_step

theorem choice (executable : Loader.Executable) : Calm (Execve.Choice.read executable) := by
  unfold Execve.Choice.read
  repeat' cm_step

theorem interpreterOpenFailure : Calm readInterpreterOpenFailure := by
  unfold readInterpreterOpenFailure
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.readInterpreterOpenFailure?))))
  repeat' first
    | with_reducible exact peekAnswers _
    | with_reducible exact discard (readAnswers _)
    | cm_step

theorem yieldChoice : Calm Exit.YieldChoice.read := by
  unfold Exit.YieldChoice.read
  repeat' first
    | with_reducible exact readIfNext _
    | cm_step

end Calm


/-! ### Steps in `ExceptT` -/

/-- A step in `ExceptT ε SysM` that only reads. -/
def ExceptCalm {ε α : Type} (x : ExceptT ε SysM α) : Prop := Calm x.run

namespace ExceptCalm

theorem bind {ε α β : Type} {x : ExceptT ε SysM α} {f : α → ExceptT ε SysM β}
    (first : ExceptCalm x) (rest : ∀ a, ExceptCalm (f a)) : ExceptCalm (x >>= f) := by
  unfold ExceptCalm at *
  rw [ExceptT.run_bind]
  refine Calm.bind first (fun r => ?_)
  cases r with
  | ok a => exact rest a
  | error e => exact Calm.ret _

theorem ret {ε α : Type} (a : α) : ExceptCalm (pure a : ExceptT ε SysM α) := Calm.ret _

theorem fail {ε α : Type} (e : ε) : ExceptCalm (throw e : ExceptT ε SysM α) := Calm.ret _

theorem lift {ε α : Type} {op : SysM α} (reads : Calm op) :
    ExceptCalm (liftM op : ExceptT ε SysM α) := Calm.map Except.ok reads

theorem mk {ε α : Type} {op : SysM (Except ε α)} (reads : Calm op) :
    ExceptCalm (ExceptT.mk op) := reads

theorem branch {ε α : Type} (c : Prop) [Decidable c] (yes no : ExceptT ε SysM α)
    (left : ExceptCalm yes) (right : ExceptCalm no) : ExceptCalm (if c then yes else no) := by
  split <;> assumption

theorem share {ε α γ β : Type} {v : β → ExceptT ε SysM γ}
    {b : (β → ExceptT ε SysM γ) → ExceptT ε SysM α} (each : ∀ y, ExceptCalm (v y))
    (body : ∀ j, (∀ y, ExceptCalm (j y)) → ExceptCalm (b j)) : ExceptCalm (b v) := by
  intro ctx last value ran
  exact body v each ran

theorem loop {ε α β : Type} (items : List α) (init : β)
    (f : α → β → ExceptT ε SysM (ForInStep β)) (each : ∀ x b, ExceptCalm (f x b)) :
    ExceptCalm (forIn items init f) := by
  induction items generalizing init with
  | nil => simp only [List.forIn_nil]; exact ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind (each x init) (fun step => ?_)
    cases step with
    | done b => exact ret b
    | yield b => exact ih b

end ExceptCalm

/-- One structural step of a walk in `ExceptT` that only reads. -/
local macro "exc_step" : tactic => `(tactic| first
  | execve_jp
  | execve_let
  | with_reducible apply ExceptCalm.ret
  | with_reducible apply ExceptCalm.fail
  | with_reducible exact ExceptCalm.lift (Calm.access ..)
  | with_reducible exact ExceptCalm.lift Calm.space
  | with_reducible exact ExceptCalm.lift Calm.getState
  | with_reducible exact ExceptCalm.lift Calm.task
  | with_reducible exact ExceptCalm.lift Calm.fsContext
  | with_reducible exact ExceptCalm.lift (Calm.checkUserString ..)
  | with_reducible exact ExceptCalm.lift (Calm.readIfNext _)
  | with_reducible exact ExceptCalm.lift (Calm.readLeadingError ..)
  | with_reducible exact ExceptCalm.lift (Calm.stop _)
  | with_reducible exact ExceptCalm.lift (Calm.ret _)
  | with_reducible exact ExceptCalm.lift (Calm.map _ (Calm.readLeadingError ..))
  | with_reducible exact ExceptCalm.mk (Calm.map _ (Calm.reply _))
  | with_reducible exact ExceptCalm.mk (Calm.reply _)
  | with_reducible exact ExceptCalm.mk (Calm.bind (Calm.reply _) (fun _ => Calm.ret _))
  | with_reducible apply ExceptCalm.branch
  | with_reducible refine ExceptCalm.bind ?_ (fun _ => ?_)
  | (try dsimp (config := { zeta := false }) only) <;> split)

theorem except_pointersLoop (fuel address : Nat) (reversed : List Nat) :
    ExceptCalm ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.pointers.loop)
      fuel address reversed) := by
  induction fuel generalizing address reversed with
  | zero =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve
        `LinuxUser.Syscalls.Execve.pointers.loop))))
    exact ExceptCalm.fail _
  | succ fuel ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve
        `LinuxUser.Syscalls.Execve.pointers.loop))))
    repeat' first
      | with_reducible exact ih _ _
      | exc_step

theorem except_pointers (address : Nat) :
    ExceptCalm ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.pointers)
      address) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.pointers))))
  repeat' first
    | with_reducible exact except_pointersLoop ..
    | exc_step

theorem except_growthGap :
    ExceptCalm (privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.growthGap) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.growthGap))))
  exact ExceptCalm.lift (Calm.stop _)

theorem except_strings (pointers : List Nat) (budget used : Nat) (mayFail : Nat → Bool) :
    ExceptCalm ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.strings)
      pointers budget used mayFail) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.strings))))
  repeat' first
    | (refine ExceptCalm.loop _ _ _ (fun address state => ?_))
    | with_reducible exact except_growthGap
    | exc_step

theorem except_input (path : List UInt8) (argv envp stackLimit : Nat) (mayFail : Nat → Bool) :
    ExceptCalm (input path argv envp stackLimit mayFail) := by
  unfold input
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.input))))
  repeat' first
    | with_reducible exact except_pointers _
    | with_reducible exact except_strings ..
    | with_reducible exact except_growthGap
    | exc_step

theorem except_readLeadingErrno (errors : Errno → Bool) :
    Calm ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.readLeadingErrno?)
      errors) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.readLeadingErrno?))))
  repeat' first
    | with_reducible exact Calm.readLeadingError ..
    | cm_step

theorem except_refuseBefore {α : Type} (failure : Loader.Failure) (pending : Option Errno) :
    ExceptCalm ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.refuseBefore)
      (α := α) failure pending) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.refuseBefore))))
  repeat' exc_step

set_option maxHeartbeats 3200000 in
theorem except_openExecutable (path : List UInt8) (interpreter : Option (Option Errno)) :
    ExceptCalm (openExecutable path interpreter) := by
  unfold openExecutable
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve
      `LinuxUser.Syscalls.Execve.openExecutable))))
  repeat' first
    | with_reducible exact ExceptCalm.lift (except_readLeadingErrno _)
    | with_reducible exact except_refuseBefore ..
    | exc_step

theorem calm_openExecutable (path : List UInt8) (interpreter : Option (Option Errno)) :
    Calm (openExecutable path interpreter).run :=
  except_openExecutable path interpreter

theorem calm_input (path : List UInt8) (argv envp stackLimit : Nat) (mayFail : Nat → Bool) :
    Calm (input path argv envp stackLimit mayFail).run :=
  except_input path argv envp stackLimit mayFail


/-! ## The walk of `Execve.execute` with the event log -/

/-- From any state with kernel `k` and event log `E`, a successful run of `op` ends in `T`. -/
def OutcomesC (k : KernelData) (E : List Event) (T : Outcome → Context → Prop)
    (op : SysM Outcome) : Prop :=
  ∀ {ctx last out}, calmView ctx = (k, E) → op.run ctx = .ok (out, last) → T out last

namespace OutcomesC

theorem calm_bind {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} {α : Type} {a : SysM α} {f : α → SysM Outcome} (calm : Calm a)
    (rest : ∀ v, OutcomesC k E T (f v)) : OutcomesC k E T (a >>= f) := by
  intro ctx last out held ran
  obtain ⟨v, mid, first, tail⟩ := run_bind_ok ran
  exact rest v ((calm first).trans held) tail

theorem getContext {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} (f : Context → SysM Outcome)
    (rest : ∀ c, c.kernel = k → c.events = E → OutcomesC k E T (f c)) :
    OutcomesC k E T (get >>= f) := by
  intro ctx last out held ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  cases left
  exact rest _ (congrArg Prod.fst held) (congrArg Prod.snd held) held right

theorem ret_at {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} {out : Outcome} (good : ∀ c, calmView c = (k, E) → T out c) :
    OutcomesC k E T (pure out) := by
  rintro ctx _ _ held ⟨⟩
  exact good ctx held

theorem stop {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} (err : Stop) : OutcomesC k E T (throw err) := by
  rintro _ _ _ _ ⟨⟩

theorem stop_bind {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} {α : Type} (err : Stop) (f : α → SysM Outcome) :
    OutcomesC k E T ((throw err : SysM α) >>= f) := by
  intro ctx last out _ ran
  obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
  cases bad

theorem branch {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} (c : Prop) [Decidable c] (yes no : SysM Outcome)
    (left : c → OutcomesC k E T yes) (right : ¬ c → OutcomesC k E T no) :
    OutcomesC k E T (if c then yes else no) := by
  split
  · exact left ‹_›
  · exact right ‹_›

theorem flag_possible {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} {t : Task} (flag : t.credentials.processLimitFlag = .possible)
    {yes no : SysM Outcome} (left : OutcomesC k E T yes) :
    OutcomesC k E T (if (t.credentials.processLimitFlag == .possible) = true then yes else no) := by
  have holds : (t.credentials.processLimitFlag == .possible) = true := by rw [flag]; decide
  intro ctx last out held ran
  rw [if_pos holds] at ran
  exact left held ran

theorem flag_clear {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} {t : Task} (flag : t.credentials.processLimitFlag = .clear)
    {yes no : SysM Outcome} (right : OutcomesC k E T no) :
    OutcomesC k E T (if (t.credentials.processLimitFlag == .possible) = true then yes else no) := by
  have fails : ¬ (t.credentials.processLimitFlag == .possible) = true := by rw [flag]; decide
  intro ctx last out held ran
  rw [if_neg fails] at ran
  exact right held ran

theorem task_at {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} {known : Task} {f : Task → SysM Outcome}
    (held : k.currentTask? = some known) (rest : OutcomesC k E T (f known)) :
    OutcomesC k E T (getCurrentTask >>= f) := by
  intro ctx last out allowed ran
  obtain ⟨v, mid, first, tail⟩ := run_bind_ok ran
  obtain ⟨same, found⟩ := run_getCurrentTask first
  have at0 : ctx.kernel = k := congrArg Prod.fst allowed
  rw [at0] at found
  obtain rfl : known = v := Option.some.inj (held.symm.trans found)
  exact rest (by rw [same]; exact allowed) tail

theorem current_at {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} {known : Tid} {f : Tid → SysM Outcome}
    (held : k.current = some known) (rest : OutcomesC k E T (f known)) :
    OutcomesC k E T (getCurrent >>= f) := by
  intro ctx last out allowed ran
  obtain ⟨v, mid, first, tail⟩ := run_bind_ok ran
  obtain ⟨same, found⟩ := run_getCurrent first
  have at0 : ctx.kernel = k := congrArg Prod.fst allowed
  rw [at0] at found
  obtain rfl : known = v := Option.some.inj (held.symm.trans found)
  exact rest (by rw [same]; exact allowed) tail

theorem modify {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} {tid : Tid} {old : Task} {g : Task → Task}
    {f : Unit → SysM Outcome} (current : k.current = some tid) (found : k.task? tid = some old)
    (rest : ∀ v, OutcomesC (k.setTask tid (g old)) E T (f v)) :
    OutcomesC k E T (modifyCurrentTask g >>= f) := by
  intro ctx last out allowed ran
  obtain ⟨v, mid, first, tail⟩ := run_bind_ok ran
  obtain ⟨tid', task', current', found', kernel', events'⟩ := run_modifyCurrentTask first
  have at0 : ctx.kernel = k := congrArg Prod.fst allowed
  have ev0 : ctx.events = E := congrArg Prod.snd allowed
  rw [at0] at current' found' kernel'
  obtain rfl : tid = tid' := Option.some.inj (current.symm.trans current')
  obtain rfl : old = task' := Option.some.inj (found.symm.trans found')
  refine rest v ?_ tail
  show (mid.kernel, mid.events) = _
  rw [kernel', events', ev0]

theorem clearLimit {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} {tid : Tid} {old : Task} {f : Unit → SysM Outcome}
    (current : k.current = some tid) (found : k.task? tid = some old)
    (rest : ∀ v, OutcomesC (k.setTask tid (limitCleared old)) E T (f v)) :
    OutcomesC k E T
      (modifyCurrentTask (fun task => { task with credentials.processLimitFlag := .clear }) >>= f) :=
  modify current found rest

theorem refresh {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} {tid : Tid} {old : Task} {f : Unit → SysM Outcome}
    (current : k.current = some tid) (found : k.task? tid = some old)
    (rest : ∀ v, OutcomesC (k.setTask tid (Rseq.scheduleRefresh (limitCleared old))) E T (f v)) :
    OutcomesC (k.setTask tid (limitCleared old)) E T
      (modifyCurrentTask Rseq.scheduleRefresh >>= f) := by
  have current' : (k.setTask tid (limitCleared old)).current = some tid := current
  have found' : (k.setTask tid (limitCleared old)).task? tid = some (limitCleared old) := by
    rw [task?_setTask, if_pos rfl]
  intro ctx last out held ran
  refine modify current' found' (fun v => ?_) held ran
  intro ctx' last' out' held' ran'
  rw [setTask_setTask_of_present found] at held'
  exact rest v held' ran'

theorem refuse_at {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} (returns : ∀ value c, calmView c = (k, E) → T (.returns value) c)
    (failure : Loader.Failure) : OutcomesC k E T (refuse failure) := by
  intro ctx last out held ran
  cases failure <;> cases ran
  exact returns _ _ held

theorem share {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} {β : Type} {v : β → SysM Outcome} {b : (β → SysM Outcome) → SysM Outcome}
    (each : ∀ y, OutcomesC k E T (v y))
    (body : ∀ j, (∀ y, OutcomesC k E T (j y)) → OutcomesC k E T (b j)) : OutcomesC k E T (b v) := by
  intro ctx last out held ran
  exact body v each held ran

theorem share2 {k : KernelData} {E : List Event} {T : Outcome → Context → Prop} {β δ : Type} {v : β → δ → SysM Outcome}
    {b : (β → δ → SysM Outcome) → SysM Outcome} (each : ∀ y z, OutcomesC k E T (v y z))
    (body : ∀ j, (∀ y z, OutcomesC k E T (j y z)) → OutcomesC k E T (b j)) :
    OutcomesC k E T (b v) := by
  intro ctx last out held ran
  exact body v each held ran

end OutcomesC

set_option maxHeartbeats 8000000 in
/-- `execute_walk` with the event log: up to `Execve.complete` a lone caller's `execve` emits no
event, so a return leaves the log `E` it started from and `complete` starts from it. -/
theorem execute_trace {k : KernelData} {E : List Event} {tid : Tid} {task : Task}
    {T : Outcome → Context → Prop}
    {raw : RawArguments} (current : k.current = some tid) (found : k.task? tid = some task)
    (alone : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true)
    (ret0 : ∀ value c, calmView c = (k, E) → T (.returns value) c)
    (retL : task.credentials.processLimitFlag = .possible →
      ∀ value c, calmView c = (k.setTask tid (limitCleared task), E) → T (.returns value) c)
    (ret1 : ∀ value c, calmView c = (k.setTask tid (Rseq.scheduleRefresh (limitCleared task)), E) →
      T (.returns value) c)
    (leaf : ∀ work, OutcomesC (k.setTask tid (Rseq.scheduleRefresh (limitCleared task))) E T
      (Execve.complete work)) :
    OutcomesC k E T (Execve.execute raw) := by
  have task0 : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  cases flagEq : task.credentials.processLimitFlag with
  | possible =>
    have possible := flagEq
    have retL := retL possible
    have taskL : (k.setTask tid (limitCleared task)).currentTask? = some (limitCleared task) := by
      show (k.setTask tid (limitCleared task)).current.bind
        (k.setTask tid (limitCleared task)).task? = _
      rw [show (k.setTask tid (limitCleared task)).current = some tid from current, Option.bind_some,
        task?_setTask, if_pos rfl]
    have current1 : (k.setTask tid (Rseq.scheduleRefresh (limitCleared task))).current = some tid :=
      current
    unfold Execve.execute
    repeat' first
      | with_reducible exact OutcomesC.ret_at (ret0 _)
      | with_reducible exact OutcomesC.ret_at (retL _)
      | with_reducible exact OutcomesC.ret_at (ret1 _)
      | with_reducible apply OutcomesC.stop
      | with_reducible apply OutcomesC.stop_bind
      | with_reducible exact leaf _
      | execve_jp
      | with_reducible refine OutcomesC.flag_possible possible ?_
      | execve_let
      | with_reducible exact OutcomesC.refuse_at ret0 _
      | with_reducible exact OutcomesC.refuse_at retL _
      | with_reducible exact OutcomesC.refuse_at ret1 _
      | with_reducible refine OutcomesC.task_at task0 ?_
      | with_reducible refine OutcomesC.task_at taskL ?_
      | with_reducible refine OutcomesC.current_at current1 ?_
      | with_reducible refine OutcomesC.clearLimit current found (fun _ => ?_)
      | with_reducible refine OutcomesC.refresh current found (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind Calm.peekError (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind Calm.pathAllocation (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (Calm.checkUserString ..) (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind Calm.space (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind Calm.process (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (Calm.require ..) (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (Calm.ret _) (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (calm_openExecutable _ _) (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (calm_input ..) (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (Calm.discard (Calm.requireThat ..)) (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (Calm.readIfNext _) (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind Calm.interpreterOpenFailure (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (Calm.choice _) (fun _ => ?_)
      | with_reducible refine OutcomesC.getContext _ (fun _ kernelHeld _ => ?_)
      | with_reducible refine OutcomesC.branch _ _ _ (fun _ => ?_) (fun hasPeers => ?_)
      | (try dsimp (config := { zeta := false }) only) <;> split
    all_goals
      rw [← kernelHeld] at alone
      exact (hasPeers alone).elim
  | clear =>
    have clear := flagEq
    have notPossible : task.credentials.processLimitFlag ≠ .possible := by rw [flagEq]; decide
    rw [limitCleared_of_ne notPossible] at ret1 leaf
    have current1 : (k.setTask tid (Rseq.scheduleRefresh task)).current = some tid := current
    unfold Execve.execute
    repeat' first
      | with_reducible exact OutcomesC.ret_at (ret0 _)
      | with_reducible exact OutcomesC.ret_at (ret1 _)
      | with_reducible apply OutcomesC.stop
      | with_reducible apply OutcomesC.stop_bind
      | with_reducible exact leaf _
      | execve_jp
      | with_reducible refine OutcomesC.flag_clear clear ?_
      | execve_let
      | with_reducible exact OutcomesC.refuse_at ret0 _
      | with_reducible exact OutcomesC.refuse_at ret1 _
      | with_reducible refine OutcomesC.task_at task0 ?_
      | with_reducible refine OutcomesC.current_at current1 ?_
      | with_reducible refine OutcomesC.modify current found (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind Calm.peekError (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind Calm.pathAllocation (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (Calm.checkUserString ..) (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind Calm.space (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind Calm.process (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (Calm.require ..) (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (Calm.ret _) (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (calm_openExecutable _ _) (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (calm_input ..) (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (Calm.discard (Calm.requireThat ..)) (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (Calm.readIfNext _) (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind Calm.interpreterOpenFailure (fun _ => ?_)
      | with_reducible refine OutcomesC.calm_bind (Calm.choice _) (fun _ => ?_)
      | with_reducible refine OutcomesC.getContext _ (fun _ kernelHeld _ => ?_)
      | with_reducible refine OutcomesC.branch _ _ _ (fun _ => ?_) (fun hasPeers => ?_)
      | (try dsimp (config := { zeta := false }) only) <;> split
    all_goals
      rw [← kernelHeld] at alone
      exact (hasPeers alone).elim


/-- `execute_trace` as a case split: a lone caller's successful `execve` either returns with its
kernel at one of the three walk states and its log unchanged, or is `complete work` run from the
refreshed row with the log unchanged. -/
theorem execute_cases {k : KernelData} {tid : Tid} {task : Task} {raw : RawArguments}
    {ctx last : Context} {out : Outcome} (current : k.current = some tid)
    (found : k.task? tid = some task)
    (alone : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true)
    (start : ctx.kernel = k) (ran : (Execve.execute raw).run ctx = .ok (out, last)) :
    (∃ value, out = .returns value ∧ last.events = ctx.events ∧
      (last.kernel = k ∨
        (task.credentials.processLimitFlag = .possible ∧
          last.kernel = k.setTask tid (limitCleared task)) ∨
        last.kernel = k.setTask tid (Rseq.scheduleRefresh (limitCleared task)))) ∨
    (∃ work mid, mid.kernel = k.setTask tid (Rseq.scheduleRefresh (limitCleared task)) ∧
      mid.events = ctx.events ∧ (Execve.complete work).run mid = .ok (out, last)) := by
  exact execute_trace (E := ctx.events)
    (T := fun out last =>
      (∃ value, out = .returns value ∧ last.events = ctx.events ∧
        (last.kernel = k ∨
          (task.credentials.processLimitFlag = .possible ∧
            last.kernel = k.setTask tid (limitCleared task)) ∨
          last.kernel = k.setTask tid (Rseq.scheduleRefresh (limitCleared task)))) ∨
      (∃ work mid, mid.kernel = k.setTask tid (Rseq.scheduleRefresh (limitCleared task)) ∧
        mid.events = ctx.events ∧ (Execve.complete work).run mid = .ok (out, last)))
    current found alone
    (fun value c held => .inl ⟨value, rfl, congrArg Prod.snd held, .inl (congrArg Prod.fst held)⟩)
    (fun possible value c held =>
      .inl ⟨value, rfl, congrArg Prod.snd held, .inr (.inl ⟨possible, congrArg Prod.fst held⟩)⟩)
    (fun value c held =>
      .inl ⟨value, rfl, congrArg Prod.snd held, .inr (.inr (congrArg Prod.fst held))⟩)
    (fun work => by
      intro mid last' out' held ran'
      exact .inr ⟨work, mid, congrArg Prod.fst held, congrArg Prod.snd held, ran'⟩)
    (Prod.ext start rfl) ran

end ProvableZdr.Gate.LinuxLemmas.Execve.Trace
