import ProvableZdr.Gate.LinuxLemmas.Loader
import ProvableZdr.Gate.LinuxLemmas.Close
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Llama2c.Deploy.Executable
import LinuxUser.Syscalls.Execve

/-!
# The `execve` step (lean-x86)

The model reworked `Execve.execute`. Besides opening the ELF interpreter (`PT_INTERP`) and building
`layout.image … (some file) interpreter`, the call now:
- refuses with an environment gap an `EAGAIN` reply while the caller's RLIMIT_NPROC flag is
  `.possible`, and otherwise clears that flag once the path is copied (`limitCleared`);
- opens the executable in `ExceptT Loader.Failure` (`openExecutable path none`), whose refusals go
  through `refuse`, and checks the open-file allocation and the open callback;
- checks the argument copy's stack growth (`input … mayFail`);
- reads the loader's choices with the public `Execve.Choice.read`, the `ENOEXEC` and `ENOMEM`
  allocation answers with `readIfNext`, and the de-threading yield with `Exit.YieldChoice.read`;
- installs the released kernel with `setReleased` and starts at `Loader.entryPoint`.

The gate's executions exec only the engine, whose ELF has no `PT_INTERP` (`program_static`). The
generic step proofs (any caller, any file) walk the new call with `execute_walk`, which covers every
interpreter: up to `Execve.complete` the call only reads, apart from the two task updates above.

`Reads` and `Outcomes` restate `Walk.Reads` and `Execs.Outcomes` (`Machine/ChildTransfers.lean`,
`Machine/ChildExecve.lean`) with the same bodies, so that this module needs none of the gate's
machine proofs; the gate's names unfold to them.
-/

namespace ProvableZdr.Gate.LinuxLemmas.Execve
open LinuxUser LinuxUser.Syscalls LinuxUserPrelude LinuxUserProofs

/-! ## The deployed engine has no interpreter -/

/-- The engine program the gate's child execs has no `PT_INTERP` header. -/
theorem program_static : Llama2c.Deploy.program.interpreterHeader = none :=
  engineElf_static _ Llama2c.Deploy.read_engine

/-! ## The RLIMIT_NPROC flag `execve` clears -/

/-- The caller once `execve` has copied the path: its RLIMIT_NPROC flag is clear. -/
def limitCleared (t : Task) : Task := { t with credentials.processLimitFlag := .clear }

/-- A task whose flag is not `.possible` is unchanged. -/
theorem limitCleared_of_ne {t : Task} (h : t.credentials.processLimitFlag ≠ .possible) :
    limitCleared t = t := by
  have clear : t.credentials.processLimitFlag = .clear := by
    cases e : t.credentials.processLimitFlag
    · rfl
    · exact absurd e h
  unfold limitCleared
  rw [← clear]

@[simp] theorem limitCleared_process (t : Task) : (limitCleared t).process = t.process := rfl
@[simp] theorem limitCleared_space (t : Task) : (limitCleared t).space = t.space := rfl
@[simp] theorem limitCleared_fileTable (t : Task) : (limitCleared t).fileTable = t.fileTable := rfl
@[simp] theorem limitCleared_phase (t : Task) : (limitCleared t).phase = t.phase := rfl
@[simp] theorem limitCleared_rseq (t : Task) : (limitCleared t).rseq = t.rseq := rfl
@[simp] theorem limitCleared_rseqNotify (t : Task) : (limitCleared t).rseqNotify = t.rseqNotify := rfl
@[simp] theorem limitCleared_fsContext (t : Task) : (limitCleared t).fsContext = t.fsContext := rfl
@[simp] theorem limitCleared_seccompFilters (t : Task) :
    (limitCleared t).seccompFilters = t.seccompFilters := rfl
@[simp] theorem limitCleared_signalFault (t : Task) : (limitCleared t).signalFault = t.signalFault := rfl
@[simp] theorem limitCleared_noNewPrivs (t : Task) : (limitCleared t).noNewPrivs = t.noNewPrivs := rfl
@[simp] theorem limitCleared_robustHead (t : Task) : (limitCleared t).robustHead = t.robustHead := rfl
@[simp] theorem limitCleared_clearChildTid (t : Task) :
    (limitCleared t).clearChildTid = t.clearChildTid := rfl

/-! ## The private steps of `Execve`, by name -/

/-- `Execve.openExecutable` (private): the open of the executable (`none`) or of the interpreter
(`some chosen`, with the reply's chosen failure). -/
abbrev openExecutable : List UInt8 → Option (Option Errno) →
    ExceptT Loader.Failure SysM Files.StatResult.FoundFile :=
  privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.openExecutable

/-- `Execve.input` (private): the argument and environment strings. -/
abbrev input : List UInt8 → Nat → Nat → Nat → (Nat → Bool) → ExceptT Errno SysM Loader.Input :=
  privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.input

/-- `Execve.launchFor` (private): the launch record. -/
abbrev launchFor : KernelData → Loader.Configuration → Task → Process → Loader.Launch :=
  privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.launchFor

/-- `Execve.refuse` (private): a refused load returns, or stops. -/
abbrev refuse : Loader.Failure → SysM Outcome :=
  privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.refuse

/-- `Execve.readInterpreterOpenFailure?` (private): the interpreter open's chosen failure. -/
abbrev readInterpreterOpenFailure : SysM (Option Errno) :=
  privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.readInterpreterOpenFailure?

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

/-- `op` only reads: no successful run changes the kernel (`Walk.Reads`). -/
def Reads {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last value}, op.run ctx = .ok (value, last) → last.kernel = ctx.kernel

namespace Reads

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β} (first : Reads a)
    (rest : ∀ x, Reads (f x)) : Reads (a >>= f) := by
  intro ctx last value ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact (rest x right).trans (first left)

theorem ret {α : Type} (x : α) : Reads (pure x : SysM α) := by
  rintro _ _ _ ⟨⟩; rfl

theorem stop {α : Type} (err : Stop) : Reads (throw err : SysM α) := by
  rintro _ _ _ ⟨⟩

theorem getState : Reads (get : SysM Context) := by
  rintro _ _ _ ⟨⟩; rfl

theorem answer : Reads readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ ran
  cases answers <;> cases ran; rfl

theorem branch {α : Type} (c : Prop) [Decidable c] (yes no : SysM α) (left : Reads yes)
    (right : Reads no) : Reads (if c then yes else no) := by
  split <;> assumption

theorem map {α β : Type} {op : SysM α} (f : α → β) (reads : Reads op) : Reads (f <$> op) := by
  intro ctx last value ran
  rw [StateT.run_map] at ran
  cases inner : op.run ctx with
  | error stop => rw [inner] at ran; cases ran
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [inner] at ran
    cases ran
    exact reads inner

theorem discard {α : Type} {op : SysM α} (reads : Reads op) : Reads (Functor.discard op) :=
  map (fun _ => ()) reads

end Reads

/-- One structural step of a walk that only reads. -/
local macro "rd_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Reads.getState
  | with_reducible exact Reads.answer
  | with_reducible apply Reads.ret
  | with_reducible apply Reads.stop
  | with_reducible refine Reads.bind ?_ (fun _ => ?_)
  | with_reducible apply Reads.branch
  | (rintro _ _ _ ⟨⟩; rfl)
  | split)

namespace Reads

theorem task : Reads getCurrentTask := by unfold getCurrentTask; repeat' rd_step
theorem current : Reads getCurrent := by unfold getCurrent; repeat' rd_step
theorem space : Reads getAddressSpace := by unfold getAddressSpace; repeat' rd_step
theorem process : Reads getProcess := by unfold getProcess; repeat' rd_step
theorem fsContext : Reads getFsContext := by unfold getFsContext; repeat' rd_step

theorem peekAnswer : Reads peekAnswer? := by unfold peekAnswer?; repeat' rd_step
theorem peekError : Reads peekError? := by
  unfold peekError?
  repeat' first | with_reducible exact peekAnswer | rd_step
theorem peekAnswers (count : Nat) : Reads (LinuxUser.Syscalls.peekAnswers count) := by
  unfold LinuxUser.Syscalls.peekAnswers; repeat' rd_step

/-- A step that reads the state and then runs from it only reads if each continuation, run from the
state it read, keeps the kernel. -/
theorem get_bind {α : Type} {f : Context → SysM α}
    (rest : ∀ c {last value}, (f c).run c = .ok (value, last) → last.kernel = c.kernel) :
    Reads (get >>= f) := by
  intro ctx last value ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  cases left
  exact rest _ right

theorem readAnswers (count : Nat) : Reads (LinuxUser.Syscalls.readAnswers count) := by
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

theorem readIfNext (answer : Answer) : Reads (LinuxUser.Syscalls.readIfNext answer) := by
  unfold LinuxUser.Syscalls.readIfNext
  repeat' first
    | with_reducible exact peekAnswer
    | with_reducible exact discard Reads.answer
    | rd_step

theorem succeeds (err : Errno) : Reads (readSucceedsOr err) := by
  unfold readSucceedsOr; repeat' rd_step

theorem readLeadingError (takes : Errno → Prop) [DecidablePred takes] (strict : Bool) :
    Reads (LinuxUser.Syscalls.readLeadingError? takes strict) := by
  unfold LinuxUser.Syscalls.readLeadingError?
  repeat' first
    | with_reducible exact peekError
    | with_reducible exact discard Reads.answer
    | rd_step

theorem liftRequire {α : Type} (x : Except MissingFact α) : Reads (LinuxUser.Syscalls.liftRequire x) := by
  cases x with
  | ok v => exact Reads.ret v
  | error fact => exact Reads.stop _

theorem require {α : Type} (r : Recorded α) (fact : MissingFact) : Reads (r.require fact) :=
  liftRequire _

theorem requireThat {α : Type} (r : Recorded α) (covered : α → Bool) (fact : MissingFact) :
    Reads (r.requireThat covered fact) := liftRequire _

theorem pathAllocation : Reads Files.CopyPathAllocation.read := by
  unfold Files.CopyPathAllocation.read
  repeat' first
    | with_reducible exact peekError
    | rd_step

theorem access (a : AddressSpace.Access) (addr count : Nat) :
    Reads (checkUserAccess a addr count) := by
  unfold checkUserAccess checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first
    | with_reducible apply succeeds
    | rd_step

theorem checkUserString (address length : Nat) :
    Reads (LinuxUser.Syscalls.checkUserString address length) := by
  unfold LinuxUser.Syscalls.checkUserString checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first
    | with_reducible apply succeeds
    | rd_step

theorem storageError : Reads Files.StatResult.readLookupStorageError? := by
  unfold Files.StatResult.readLookupStorageError?
  repeat' first
    | with_reducible exact peekError
    | rd_step

theorem reply (result : Files.StatResult.LookupResult) : Reads result.reply := by
  cases result <;> simp only [Files.StatResult.LookupResult.reply] <;>
    repeat' first
      | with_reducible exact storageError
      | rd_step

theorem choice (executable : Loader.Executable) : Reads (Execve.Choice.read executable) := by
  unfold Execve.Choice.read
  repeat' rd_step

theorem interpreterOpenFailure : Reads readInterpreterOpenFailure := by
  unfold readInterpreterOpenFailure
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.readInterpreterOpenFailure?))))
  repeat' first
    | with_reducible exact peekAnswers _
    | with_reducible exact discard (readAnswers _)
    | rd_step

theorem yieldChoice : Reads Exit.YieldChoice.read := by
  unfold Exit.YieldChoice.read
  repeat' first
    | with_reducible exact readIfNext _
    | rd_step

end Reads

/-! ### Join points

The `do` elaborator turns an `if` or `match` with code after it into `let __do_jp := fun y => rest`
and calls `__do_jp` from each arm. Unfolding that `let` copies `rest` into each arm, so a walk of a
step with many such tests grows exponentially. `execve_let` walks a join point called more than
once only once: it is replaced by an opaque function together with a proof for each call (`share`),
and `execve_jp` closes the calls with that proof. Any other `let` is unfolded. -/

/-- The number of occurrences of the loose bound variable `i` in `e`. Structural on `e`. -/
private def bvarUses (e : Lean.Expr) (i : Nat) : Nat :=
  if e.looseBVarRange ≤ i then 0 else
  match e with
  | .bvar j => if j == i then 1 else 0
  | .app f a => bvarUses f i + bvarUses a i
  | .lam _ t b _ => bvarUses t i + bvarUses b (i + 1)
  | .forallE _ t b _ => bvarUses t i + bvarUses b (i + 1)
  | .letE _ t v b _ => bvarUses t i + bvarUses v i + bvarUses b (i + 1)
  | .mdata _ b => bvarUses b i
  | .proj _ _ b => bvarUses b i
  | _ => 0

open Lean Meta Elab Tactic in
/-- At a `let` heading the walked step (the last argument of the goal's predicate): share a join
point called more than once (`<predicate>.share`, `share2`, `share3` by its arity), or unfold the
`let`. -/
elab "execve_let" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isApp do throwError "execve_let: no step"
  let op := target.appArg!.headBeta
  let .letE name type value body _ := op | throwError "execve_let: no let"
  let unfolded := mkApp target.appFn! (body.instantiate1 value)
  let arity ← forallTelescope type fun xs _ => pure xs.size
  let shared : Option Lean.Name :=
    if bvarUses body 0 ≤ 1 then none
    else match target.getAppFn with
      | .const head _ =>
        if arity = 1 then some (head ++ `share)
        else if arity = 2 then some (head ++ `share2)
        else if arity = 3 then some (head ++ `share3)
        else none
      | _ => none
  match shared with
  | none => replaceMainGoal [← goal.replaceTargetDefEq unfolded]
  | some lemmaName =>
    let b ← Term.exprToSyntax (.lam name type body .default)
    let v ← Term.exprToSyntax value
    let lem := mkCIdent lemmaName
    let saved ← saveState
    try
      if arity = 1 then
        evalTactic (← `(tactic| refine $lem (v := $v) (b := $b) (fun _ => ?_) (fun _ _ => ?_)))
      else if arity = 2 then
        evalTactic (← `(tactic| refine $lem (v := $v) (b := $b) (fun _ _ => ?_) (fun _ _ => ?_)))
      else
        evalTactic
          (← `(tactic| refine $lem (v := $v) (b := $b) (fun _ _ _ => ?_) (fun _ _ => ?_)))
    catch _ =>
      saved.restore
      replaceMainGoal [← goal.replaceTargetDefEq unfolded]

open Lean Meta Elab Tactic in
/-- Close a call of a shared join point with its proof. -/
elab "execve_jp" : tactic => withMainContext do
  let goal ← getMainGoal
  for h in (← getLCtx) do
    if h.isImplementationDetail then continue
    let ty ← instantiateMVars h.type
    unless ty.isForall do continue
    let isJp ← forallTelescope ty fun _ body =>
      pure (body.isApp && body.appArg!.getAppFn.isFVar)
    unless isJp do continue
    let saved ← saveState
    try
      let gs ← withReducible (goal.apply h.toExpr)
      if gs.isEmpty then
        replaceMainGoal []
        return
      saved.restore
    catch _ => saved.restore
  throwError "execve_jp: no join point proof applies"

/-! ### Steps in `ExceptT` -/

/-- A step in `ExceptT ε SysM` that only reads. -/
def ExceptReads {ε α : Type} (x : ExceptT ε SysM α) : Prop := Reads x.run

namespace ExceptReads

theorem bind {ε α β : Type} {x : ExceptT ε SysM α} {f : α → ExceptT ε SysM β}
    (first : ExceptReads x) (rest : ∀ a, ExceptReads (f a)) : ExceptReads (x >>= f) := by
  unfold ExceptReads at *
  rw [ExceptT.run_bind]
  refine Reads.bind first (fun r => ?_)
  cases r with
  | ok a => exact rest a
  | error e => exact Reads.ret _

theorem ret {ε α : Type} (a : α) : ExceptReads (pure a : ExceptT ε SysM α) := Reads.ret _

theorem fail {ε α : Type} (e : ε) : ExceptReads (throw e : ExceptT ε SysM α) := Reads.ret _

theorem lift {ε α : Type} {op : SysM α} (reads : Reads op) :
    ExceptReads (liftM op : ExceptT ε SysM α) := Reads.map Except.ok reads

theorem mk {ε α : Type} {op : SysM (Except ε α)} (reads : Reads op) :
    ExceptReads (ExceptT.mk op) := reads

theorem branch {ε α : Type} (c : Prop) [Decidable c] (yes no : ExceptT ε SysM α)
    (left : ExceptReads yes) (right : ExceptReads no) : ExceptReads (if c then yes else no) := by
  split <;> assumption

theorem share {ε α γ β : Type} {v : β → ExceptT ε SysM γ}
    {b : (β → ExceptT ε SysM γ) → ExceptT ε SysM α} (each : ∀ y, ExceptReads (v y))
    (body : ∀ j, (∀ y, ExceptReads (j y)) → ExceptReads (b j)) : ExceptReads (b v) := by
  intro ctx last value ran
  exact body v each ran

theorem share2 {ε α γ β δ : Type} {v : β → δ → ExceptT ε SysM γ}
    {b : (β → δ → ExceptT ε SysM γ) → ExceptT ε SysM α} (each : ∀ y z, ExceptReads (v y z))
    (body : ∀ j, (∀ y z, ExceptReads (j y z)) → ExceptReads (b j)) : ExceptReads (b v) := by
  intro ctx last value ran
  exact body v each ran

theorem share3 {ε α γ β δ η : Type} {v : β → δ → η → ExceptT ε SysM γ}
    {b : (β → δ → η → ExceptT ε SysM γ) → ExceptT ε SysM α}
    (each : ∀ y z w, ExceptReads (v y z w))
    (body : ∀ j, (∀ y z w, ExceptReads (j y z w)) → ExceptReads (b j)) : ExceptReads (b v) := by
  intro ctx last value ran
  exact body v each ran

theorem loop {ε α β : Type} (items : List α) (init : β)
    (f : α → β → ExceptT ε SysM (ForInStep β)) (each : ∀ x b, ExceptReads (f x b)) :
    ExceptReads (forIn items init f) := by
  induction items generalizing init with
  | nil => simp only [List.forIn_nil]; exact ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind (each x init) (fun step => ?_)
    cases step with
    | done b => exact ret b
    | yield b => exact ih b

end ExceptReads

/-- One structural step of a walk in `ExceptT` that only reads. -/
local macro "ex_step" : tactic => `(tactic| first
  | execve_jp
  | execve_let
  | with_reducible apply ExceptReads.ret
  | with_reducible apply ExceptReads.fail
  | with_reducible exact ExceptReads.lift (Reads.access ..)
  | with_reducible exact ExceptReads.lift Reads.space
  | with_reducible exact ExceptReads.lift Reads.getState
  | with_reducible exact ExceptReads.lift Reads.task
  | with_reducible exact ExceptReads.lift Reads.fsContext
  | with_reducible exact ExceptReads.lift (Reads.checkUserString ..)
  | with_reducible exact ExceptReads.lift (Reads.readIfNext _)
  | with_reducible exact ExceptReads.lift (Reads.readLeadingError ..)
  | with_reducible exact ExceptReads.lift (Reads.stop _)
  | with_reducible exact ExceptReads.lift (Reads.ret _)
  | with_reducible exact ExceptReads.lift (Reads.map _ (Reads.readLeadingError ..))
  | with_reducible exact ExceptReads.mk (Reads.map _ (Reads.reply _))
  | with_reducible exact ExceptReads.mk (Reads.reply _)
  | with_reducible exact ExceptReads.mk (Reads.bind (Reads.reply _) (fun _ => Reads.ret _))
  | with_reducible apply ExceptReads.branch
  | with_reducible refine ExceptReads.bind ?_ (fun _ => ?_)
  | (try dsimp (config := { zeta := false }) only) <;> split)

theorem except_pointersLoop (fuel address : Nat) (reversed : List Nat) :
    ExceptReads ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.pointers.loop)
      fuel address reversed) := by
  induction fuel generalizing address reversed with
  | zero =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve
        `LinuxUser.Syscalls.Execve.pointers.loop))))
    exact ExceptReads.fail _
  | succ fuel ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve
        `LinuxUser.Syscalls.Execve.pointers.loop))))
    repeat' first
      | with_reducible exact ih _ _
      | ex_step

theorem except_pointers (address : Nat) :
    ExceptReads ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.pointers)
      address) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.pointers))))
  repeat' first
    | with_reducible exact except_pointersLoop ..
    | ex_step

theorem except_growthGap :
    ExceptReads (privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.growthGap) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.growthGap))))
  exact ExceptReads.lift (Reads.stop _)

theorem except_strings (pointers : List Nat) (budget used : Nat) (mayFail : Nat → Bool) :
    ExceptReads ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.strings)
      pointers budget used mayFail) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.strings))))
  repeat' first
    | (refine ExceptReads.loop _ _ _ (fun address state => ?_))
    | with_reducible exact except_growthGap
    | ex_step

theorem except_input (path : List UInt8) (argv envp stackLimit : Nat) (mayFail : Nat → Bool) :
    ExceptReads (input path argv envp stackLimit mayFail) := by
  unfold input
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.input))))
  repeat' first
    | with_reducible exact except_pointers _
    | with_reducible exact except_strings ..
    | with_reducible exact except_growthGap
    | ex_step

theorem except_readLeadingErrno (errors : Errno → Bool) :
    Reads ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.readLeadingErrno?)
      errors) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.readLeadingErrno?))))
  repeat' first
    | with_reducible exact Reads.readLeadingError ..
    | rd_step

theorem except_refuseBefore {α : Type} (failure : Loader.Failure) (pending : Option Errno) :
    ExceptReads ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.refuseBefore)
      (α := α) failure pending) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.refuseBefore))))
  repeat' ex_step

set_option maxHeartbeats 3200000 in
theorem except_openExecutable (path : List UInt8) (interpreter : Option (Option Errno)) :
    ExceptReads (openExecutable path interpreter) := by
  unfold openExecutable
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve
      `LinuxUser.Syscalls.Execve.openExecutable))))
  repeat' first
    | with_reducible exact ExceptReads.lift (except_readLeadingErrno _)
    | with_reducible exact except_refuseBefore ..
    | ex_step

theorem reads_openExecutable (path : List UInt8) (interpreter : Option (Option Errno)) :
    Reads (openExecutable path interpreter).run :=
  except_openExecutable path interpreter

theorem reads_input (path : List UInt8) (argv envp stackLimit : Nat) (mayFail : Nat → Bool) :
    Reads (input path argv envp stackLimit mayFail).run :=
  except_input path argv envp stackLimit mayFail

/-! ## The walk of `Execve.execute` -/

/-- From any state whose kernel satisfies `S`, a successful run of `op` ends in `T`
(`Execs.Outcomes`). -/
def Outcomes (S : KernelData → Prop) (T : Outcome → KernelData → Prop) (op : SysM Outcome) :
    Prop :=
  ∀ {ctx last out}, S ctx.kernel → op.run ctx = .ok (out, last) → T out last.kernel

namespace Outcomes

theorem reads_bind {S T} {α : Type} {a : SysM α} {f : α → SysM Outcome} (reads : Reads a)
    (rest : ∀ v, Outcomes S T (f v)) : Outcomes S T (a >>= f) := by
  intro ctx last out held ran
  obtain ⟨v, mid, first, tail⟩ := run_bind_ok ran
  exact rest v (by rw [reads first]; exact held) tail

theorem getContext {S T} (f : Context → SysM Outcome)
    (rest : ∀ c, S c.kernel → Outcomes S T (f c)) : Outcomes S T (get >>= f) := by
  intro ctx last out held ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  cases left
  exact rest _ held held right

theorem ret_at {T} {k : KernelData} {out : Outcome} (good : T out k) :
    Outcomes (· = k) T (pure out) := by
  rintro ctx _ _ held ⟨⟩
  have at0 : ctx.kernel = k := held
  rw [at0]
  exact good

theorem stop {S T} (err : Stop) : Outcomes S T (throw err) := by
  rintro _ _ _ _ ⟨⟩

theorem stop_bind {S T} {α : Type} (err : Stop) (f : α → SysM Outcome) :
    Outcomes S T ((throw err : SysM α) >>= f) := by
  intro ctx last out _ ran
  obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
  cases bad

theorem branch {S T} (c : Prop) [Decidable c] (yes no : SysM Outcome)
    (left : c → Outcomes S T yes) (right : ¬ c → Outcomes S T no) :
    Outcomes S T (if c then yes else no) := by
  split
  · exact left ‹_›
  · exact right ‹_›

/-- The RLIMIT_NPROC test of a caller whose flag is `.possible`. -/
theorem flag_possible {S T} {t : Task} (flag : t.credentials.processLimitFlag = .possible)
    {yes no : SysM Outcome} (left : Outcomes S T yes) :
    Outcomes S T (if (t.credentials.processLimitFlag == .possible) = true then yes else no) := by
  have holds : (t.credentials.processLimitFlag == .possible) = true := by rw [flag]; decide
  intro ctx last out held ran
  rw [if_pos holds] at ran
  exact left held ran

/-- The RLIMIT_NPROC test of a caller whose flag is `.clear`. -/
theorem flag_clear {S T} {t : Task} (flag : t.credentials.processLimitFlag = .clear)
    {yes no : SysM Outcome} (right : Outcomes S T no) :
    Outcomes S T (if (t.credentials.processLimitFlag == .possible) = true then yes else no) := by
  have fails : ¬ (t.credentials.processLimitFlag == .possible) = true := by rw [flag]; decide
  intro ctx last out held ran
  rw [if_neg fails] at ran
  exact right held ran

theorem task_at {T} {k : KernelData} {known : Task} {f : Task → SysM Outcome}
    (held : k.currentTask? = some known) (rest : Outcomes (· = k) T (f known)) :
    Outcomes (· = k) T (getCurrentTask >>= f) := by
  intro ctx last out allowed ran
  obtain ⟨v, mid, first, tail⟩ := run_bind_ok ran
  obtain ⟨same, found⟩ := run_getCurrentTask first
  have at0 : ctx.kernel = k := allowed
  rw [at0] at found
  obtain rfl : known = v := Option.some.inj (held.symm.trans found)
  exact rest (by rw [same]; exact allowed) tail

theorem current_at {T} {k : KernelData} {known : Tid} {f : Tid → SysM Outcome}
    (held : k.current = some known) (rest : Outcomes (· = k) T (f known)) :
    Outcomes (· = k) T (getCurrent >>= f) := by
  intro ctx last out allowed ran
  obtain ⟨v, mid, first, tail⟩ := run_bind_ok ran
  obtain ⟨same, found⟩ := run_getCurrent first
  have at0 : ctx.kernel = k := allowed
  rw [at0] at found
  obtain rfl : known = v := Option.some.inj (held.symm.trans found)
  exact rest (by rw [same]; exact allowed) tail

/-- A write of the caller's task. -/
theorem modify {T} {k : KernelData} {tid : Tid} {old : Task} {g : Task → Task}
    {f : Unit → SysM Outcome} (current : k.current = some tid) (found : k.task? tid = some old)
    (rest : ∀ v, Outcomes (· = k.setTask tid (g old)) T (f v)) :
    Outcomes (· = k) T (modifyCurrentTask g >>= f) := by
  intro ctx last out allowed ran
  obtain ⟨v, mid, first, tail⟩ := run_bind_ok ran
  obtain ⟨tid', task', current', found', kernel'⟩ := run_modifyCurrentTask first
  have at0 : ctx.kernel = k := allowed
  rw [at0] at current' found' kernel'
  obtain rfl : tid = tid' := Option.some.inj (current.symm.trans current')
  obtain rfl : old = task' := Option.some.inj (found.symm.trans found')
  exact rest v kernel' tail

/-- The RLIMIT_NPROC flag is cleared once the path is copied. -/
theorem clearLimit {T} {k : KernelData} {tid : Tid} {old : Task} {f : Unit → SysM Outcome}
    (current : k.current = some tid) (found : k.task? tid = some old)
    (rest : ∀ v, Outcomes (· = k.setTask tid (limitCleared old)) T (f v)) :
    Outcomes (· = k) T
      (modifyCurrentTask (fun task => { task with credentials.processLimitFlag := .clear }) >>= f) :=
  modify current found rest

/-- The rseq refresh after a cleared flag: both writes land in the one task row. -/
theorem refresh {T} {k : KernelData} {tid : Tid} {old : Task} {f : Unit → SysM Outcome}
    (current : k.current = some tid) (found : k.task? tid = some old)
    (rest : ∀ v, Outcomes (· = k.setTask tid (Rseq.scheduleRefresh (limitCleared old))) T (f v)) :
    Outcomes (· = k.setTask tid (limitCleared old)) T
      (modifyCurrentTask Rseq.scheduleRefresh >>= f) := by
  have current' : (k.setTask tid (limitCleared old)).current = some tid := current
  have found' : (k.setTask tid (limitCleared old)).task? tid = some (limitCleared old) := by
    rw [task?_setTask, if_pos rfl]
  intro ctx last out held ran
  refine modify current' found' (fun v => ?_) held ran
  intro ctx' last' out' held' ran'
  rw [setTask_setTask_of_present found] at held'
  exact rest v held' ran'

theorem refuse_at {T} {k : KernelData} (returns : ∀ value, T (.returns value) k)
    (failure : Loader.Failure) : Outcomes (· = k) T (refuse failure) := by
  intro ctx last out held ran
  have at0 : ctx.kernel = k := held
  cases failure <;> cases ran
  rw [at0]
  exact returns _

theorem share {S T} {β : Type} {v : β → SysM Outcome} {b : (β → SysM Outcome) → SysM Outcome}
    (each : ∀ y, Outcomes S T (v y))
    (body : ∀ j, (∀ y, Outcomes S T (j y)) → Outcomes S T (b j)) : Outcomes S T (b v) := by
  intro ctx last out held ran
  exact body v each held ran

theorem share2 {S T} {β δ : Type} {v : β → δ → SysM Outcome}
    {b : (β → δ → SysM Outcome) → SysM Outcome} (each : ∀ y z, Outcomes S T (v y z))
    (body : ∀ j, (∀ y z, Outcomes S T (j y z)) → Outcomes S T (b j)) : Outcomes S T (b v) := by
  intro ctx last out held ran
  exact body v each held ran

theorem share3 {S T} {β δ η : Type} {v : β → δ → η → SysM Outcome}
    {b : (β → δ → η → SysM Outcome) → SysM Outcome} (each : ∀ y z w, Outcomes S T (v y z w))
    (body : ∀ j, (∀ y z w, Outcomes S T (j y z w)) → Outcomes S T (b j)) :
    Outcomes S T (b v) := by
  intro ctx last out held ran
  exact body v each held ran

end Outcomes

set_option maxHeartbeats 8000000 in
/-- `execve` by a caller with no other thread, for any program: up to `Execve.complete` the call only
reads, except that it clears the caller's RLIMIT_NPROC flag when that is `.possible`, once the path is
copied (`limitCleared`), and then schedules the caller's rseq refresh. A return before the clear
leaves `k` (`ret0`), one between the two writes leaves the cleared row (`retL`), one after both the
refreshed row (`ret1`); `complete` starts from the refreshed row (`leaf`). -/
theorem execute_walk {k : KernelData} {tid : Tid} {task : Task} {T : Outcome → KernelData → Prop}
    {raw : RawArguments} (current : k.current = some tid) (found : k.task? tid = some task)
    (alone : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true)
    (ret0 : ∀ value, T (.returns value) k)
    (retL : task.credentials.processLimitFlag = .possible →
      ∀ value, T (.returns value) (k.setTask tid (limitCleared task)))
    (ret1 : ∀ value, T (.returns value) (k.setTask tid (Rseq.scheduleRefresh (limitCleared task))))
    (leaf : ∀ work, Outcomes (· = k.setTask tid (Rseq.scheduleRefresh (limitCleared task))) T
      (Execve.complete work)) :
    Outcomes (· = k) T (Execve.execute raw) := by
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
      | with_reducible exact Outcomes.ret_at (ret0 _)
      | with_reducible exact Outcomes.ret_at (retL _)
      | with_reducible exact Outcomes.ret_at (ret1 _)
      | with_reducible apply Outcomes.stop
      | with_reducible apply Outcomes.stop_bind
      | with_reducible exact leaf _
      | execve_jp
      | with_reducible refine Outcomes.flag_possible possible ?_
      | execve_let
      | with_reducible exact Outcomes.refuse_at ret0 _
      | with_reducible exact Outcomes.refuse_at retL _
      | with_reducible exact Outcomes.refuse_at ret1 _
      | with_reducible refine Outcomes.task_at task0 ?_
      | with_reducible refine Outcomes.task_at taskL ?_
      | with_reducible refine Outcomes.current_at current1 ?_
      | with_reducible refine Outcomes.clearLimit current found (fun _ => ?_)
      | with_reducible refine Outcomes.refresh current found (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind Reads.peekError (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind Reads.pathAllocation (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (Reads.checkUserString ..) (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind Reads.space (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind Reads.process (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (Reads.require ..) (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (Reads.ret _) (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (reads_openExecutable _ _) (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (reads_input ..) (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (Reads.discard (Reads.requireThat ..)) (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (Reads.readIfNext _) (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind Reads.interpreterOpenFailure (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (Reads.choice _) (fun _ => ?_)
      | with_reducible refine Outcomes.getContext _ (fun _ kernelHeld => ?_)
      | with_reducible refine Outcomes.branch _ _ _ (fun _ => ?_) (fun hasPeers => ?_)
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
      | with_reducible exact Outcomes.ret_at (ret0 _)
      | with_reducible exact Outcomes.ret_at (ret1 _)
      | with_reducible apply Outcomes.stop
      | with_reducible apply Outcomes.stop_bind
      | with_reducible exact leaf _
      | execve_jp
      | with_reducible refine Outcomes.flag_clear clear ?_
      | execve_let
      | with_reducible exact Outcomes.refuse_at ret0 _
      | with_reducible exact Outcomes.refuse_at ret1 _
      | with_reducible refine Outcomes.task_at task0 ?_
      | with_reducible refine Outcomes.current_at current1 ?_
      | with_reducible refine Outcomes.modify current found (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind Reads.peekError (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind Reads.pathAllocation (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (Reads.checkUserString ..) (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind Reads.space (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind Reads.process (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (Reads.require ..) (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (Reads.ret _) (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (reads_openExecutable _ _) (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (reads_input ..) (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (Reads.discard (Reads.requireThat ..)) (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (Reads.readIfNext _) (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind Reads.interpreterOpenFailure (fun _ => ?_)
      | with_reducible refine Outcomes.reads_bind (Reads.choice _) (fun _ => ?_)
      | with_reducible refine Outcomes.getContext _ (fun _ kernelHeld => ?_)
      | with_reducible refine Outcomes.branch _ _ _ (fun _ => ?_) (fun hasPeers => ?_)
      | (try dsimp (config := { zeta := false }) only) <;> split
    all_goals
      rw [← kernelHeld] at alone
      exact (hasPeers alone).elim

end ProvableZdr.Gate.LinuxLemmas.Execve
