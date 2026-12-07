import ProvableZdr.Gate.Proof.Machine.Quiet.HandlerFrame
import ProvableZdr.Gate.Proof.Files.MetadataResume

/-! # A walker over `SysM`, for any preorder on kernel data

`Walk.From R k op` says every successful run of `op` from a kernel related to `k` by `R` ends in a
kernel related to `k`. For a preorder `R` (`Walk.Pre R`) this composes along the binds of a handler,
so a frame for a whole handler follows from frames for the kernel updates it makes.

`ctwalk` takes one structural step of such a proof. It unfolds the handler's definitions as it
meets them; a kernel update leaves a goal `R k u` for the relation's own lemmas (`ctwalk_leaf`),
and a relation may register lemmas for whole subroutines (`ctwalk_lemma`).

Copy of `Machine/Quiet/Handlers/Walk.lean` under this namespace and with the tactics renamed
(`hwalk` is `ctwalk` here), so that both can be imported together. -/

set_option linter.unusedSectionVars false

namespace ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A preorder on kernel data. -/
class Pre (R : KernelData → KernelData → Prop) : Prop where
  refl : ∀ k, R k k
  trans : ∀ {a b c}, R a b → R b c → R a c

namespace Walk

variable {R : KernelData → KernelData → Prop}

/-- Every successful run of `op` keeps `R` from its start. -/
def Act (R : KernelData → KernelData → Prop) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last : Context} {v : α}, op.run ctx = .ok (v, last) → R ctx.kernel last.kernel

/-- Every successful run of `op` from a kernel `R`-related to `origin` ends in one. -/
def From (R : KernelData → KernelData → Prop) (origin : KernelData) {α : Type} (op : SysM α) :
    Prop :=
  ∀ {ctx last : Context} {v : α}, R origin ctx.kernel → op.run ctx = .ok (v, last) →
    R origin last.kernel

theorem run_bind_ok {α β : Type} {a : SysM α} {f : α → SysM β} {ctx last : Context} {v : β}
    (ran : (a >>= f).run ctx = .ok (v, last)) :
    ∃ x mid, a.run ctx = .ok (x, mid) ∧ (f x).run mid = .ok (v, last) := by
  rw [StateT.run_bind] at ran
  cases first : a.run ctx with
  | error stop => rw [first] at ran; cases ran
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [first] at ran
    exact ⟨x, mid, rfl, ran⟩

section
variable [Pre R]

theorem From.ret {k : KernelData} {α : Type} (v : α) : From R k (pure v : SysM α) := by
  rintro _ _ _ prior ⟨⟩; exact prior

theorem From.stop {k : KernelData} {α : Type} (err : Stop) : From R k (throw err : SysM α) := by
  rintro _ _ _ _ ⟨⟩

theorem From.seq {k : KernelData} {α β : Type} {a : SysM α} {f : α → SysM β}
    (ha : From R k a) (hf : ∀ x, From R k (f x)) : From R k (a >>= f) := by
  intro ctx last v prior ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  exact hf x (ha prior r1) r2

theorem From.getContext {k : KernelData} {α : Type} (f : Context → SysM α)
    (hf : ∀ ctx, R k ctx.kernel → From R k (f ctx)) : From R k (get >>= f) :=
  fun prior ran => hf _ prior prior
    (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem From.get {k : KernelData} : From R k (get : SysM Context) := by
  rintro _ _ _ prior ⟨⟩; exact prior

theorem From.setKernel {k u : KernelData} (h : R k u) : From R k (setKernel u) := by
  rintro _ _ _ _ ⟨⟩; exact h

theorem From.set {k : KernelData} (c : Context) (h : R k c.kernel) : From R k (set c : SysM Unit) := by
  rintro _ _ _ _ ⟨⟩; exact h

theorem From.modifyKernel {k : KernelData} (f : KernelData → KernelData)
    (h : ∀ k', R k' (f k')) : From R k (Syscalls.modifyKernel f) := by
  rintro ctx _ _ prior ⟨⟩; exact Pre.trans prior (h ctx.kernel)

theorem From.modifyCtx {k : KernelData} (f : Context → Context)
    (h : ∀ c, R k c.kernel → R k (f c).kernel) : From R k (modify f : SysM Unit) := by
  rintro ctx _ _ prior ⟨⟩; exact h ctx prior

theorem From.modifyGetCtx {k : KernelData} {α : Type} (f : Context → α × Context)
    (h : ∀ c, R k c.kernel → R k (f c).2.kernel) : From R k (modifyGet f : SysM α) := by
  intro ctx last v prior ran
  have e : f ctx = (v, last) := Except.ok.inj ran
  have : last = (f ctx).2 := by rw [e]
  subst this; exact h ctx prior

theorem From.answer {k : KernelData} : From R k readAnswer := by
  rintro ⟨kk, answers, events, failed, cpu⟩ _ _ prior ran
  cases answers <;> cases ran; exact prior

theorem From.branch {k : KernelData} {α : Type} (c : Prop) [Decidable c] (y n : SysM α)
    (hy : From R k y) (hn : From R k n) : From R k (if c then y else n) := by
  split <;> assumption

theorem From.dbranch {k : KernelData} {α : Type} (c : Prop) [Decidable c]
    (y : c → SysM α) (n : ¬c → SysM α)
    (hy : ∀ h, From R k (y h)) (hn : ∀ h, From R k (n h)) : From R k (dite c y n) := by
  by_cases h : c
  · rw [dite_eq_left_of_eq_true (eq_true h)]; exact hy h
  · rw [dite_eq_right_of_eq_false (eq_false h)]; exact hn h

theorem From.map {k : KernelData} {α β : Type} (g : α → β) {a : SysM α} (ha : From R k a) :
    From R k (g <$> a) := by
  rw [show (g <$> a) = (a >>= fun x => pure (g x)) from rfl]
  exact From.seq ha (fun _ => From.ret _)

theorem From.mapConst {k : KernelData} {α β : Type} (b : β) {a : SysM α} (ha : From R k a) :
    From R k (Functor.mapConst b a) := by
  rw [show (Functor.mapConst b a) = (a >>= fun _ => pure b) from rfl]
  exact From.seq ha (fun _ => From.ret _)

theorem From.seqRight {k : KernelData} {α β : Type} {a : SysM α} {b : SysM β}
    (ha : From R k a) (hb : From R k b) : From R k (a *> b) := by
  rw [show (a *> b) = (a >>= fun _ => b) from rfl]
  exact From.seq ha (fun _ => hb)

theorem From.seqLeft {k : KernelData} {α β : Type} {a : SysM α} {b : SysM β}
    (ha : From R k a) (hb : From R k b) : From R k (a <* b) := by
  rw [show (a <* b) = (a >>= fun x => b >>= fun _ => pure x) from rfl]
  exact From.seq ha (fun _ => From.seq hb (fun _ => From.ret _))

theorem From.liftM {k : KernelData} {α : Type} (e : Except Stop α) : From R k (liftM e : SysM α) := by
  cases e with
  | error err => rintro _ _ _ _ ⟨⟩
  | ok a => rintro _ _ _ prior ⟨⟩; exact prior

theorem From.forIn {k : KernelData} {α β : Type} (xs : List α) (init : β)
    (f : α → β → SysM (ForInStep β)) (hf : ∀ x b, From R k (f x b)) :
    From R k (forIn xs init f) := by
  induction xs generalizing init with
  | nil => simp only [List.forIn_nil]; exact From.ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine From.seq (hf x init) fun step => ?_
    cases step with
    | done b => exact From.ret b
    | yield b => exact ih b

theorem From.foldlM {k : KernelData} {α β : Type} (xs : List α) (f : β → α → SysM β) (b : β)
    (hf : ∀ a x, From R k (f a x)) : From R k (xs.foldlM f b) := by
  induction xs generalizing b with
  | nil => exact From.ret _
  | cons x xs ih => exact From.seq (hf _ _) ih

theorem From.mapM {k : KernelData} {α β : Type} (xs : List α) (f : α → SysM β)
    (hf : ∀ x, From R k (f x)) : From R k (xs.mapM f) := by
  induction xs with
  | nil => simp only [List.mapM_nil]; exact From.ret _
  | cons x xs ih =>
    simp only [List.mapM_cons]
    exact From.seq (hf x) (fun _ => From.seq ih (fun _ => From.ret _))

theorem From.forM {k : KernelData} {α : Type} (xs : List α) (f : α → SysM PUnit)
    (hf : ∀ x, From R k (f x)) : From R k (xs.forM f) := by
  induction xs with
  | nil => exact From.ret _
  | cons x xs ih => exact From.seq (hf x) (fun _ => ih)

/-- Stack growth retries the body from a grown stack: a relation that every growth keeps is kept. -/
theorem From.growing {k : KernelData} {α : Type} {body : SysM α}
    (grow : ∀ k' id start count perm kind, R k' (StackGrowth.grow k' id start count perm kind))
    (hb : From R k body) : From R k (growingStacks body) := by
  intro ctx last v prior ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran prior
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  revert prior
  induction fuel generalizing state answers with
  | zero => intro _; contradiction
  | succ fuel ih =>
    intro prior
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ _ ran (Pre.trans prior (grow ..))
      · contradiction
    · rename_i val mid ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact hb (last := mid) prior ok
    · contradiction

theorem From.growing' {k : KernelData} {α : Type} {body : SysM α} (hb : From R k body)
    (grow : ∀ k' id start count perm kind, R k' (StackGrowth.grow k' id start count perm kind)) :
    From R k (growingStacks body) := From.growing grow hb

theorem From.returning {k : KernelData} {body : RawArguments → SysM (BitVec 64)} {raw : RawArguments}
    (h : From R k (body raw)) : From R k (Handler.returning body raw) := by
  unfold Handler.returning; exact From.map _ h

theorem From.liftM_bind {k : KernelData} {α β : Type} (e : Except Stop α) (f : α → SysM β)
    (h : ∀ x, e = .ok x → From R k (f x)) : From R k (_root_.liftM e >>= f) := by
  cases he : e with
  | error err =>
    intro ctx last v prior ran
    obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
    cases r1
  | ok a =>
    intro ctx last v prior ran
    obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
    have e1 : (a, ctx) = (x, mid) := Except.ok.inj r1
    cases e1
    exact h a he prior r2

end

/-! ## Results of `Option` and `Except` computations

`OptP P o` and `ExP P e` say every result satisfies `P`. A kernel produced by such a computation
gets its frame by walking the computation the same way. -/

def OptP {α : Type} (P : α → Prop) (o : Option α) : Prop := ∀ x, o = some x → P x

def ExP {ε α : Type} (P : α → Prop) (e : Except ε α) : Prop := ∀ x, e = .ok x → P x

theorem OptP.elim {α : Type} {P : α → Prop} {o : Option α} {x : α} (h : o = some x) (w : OptP P o) :
    P x := w x h

theorem ExP.elim {ε α : Type} {P : α → Prop} {e : Except ε α} {x : α} (h : e = .ok x)
    (w : ExP P e) : P x := w x h

theorem OptP.ret {α : Type} {P : α → Prop} {x : α} (h : P x) : OptP P (pure x) := by
  rintro _ ⟨⟩; exact h

theorem OptP.someI {α : Type} {P : α → Prop} {x : α} (h : P x) : OptP P (Option.some x) := by
  rintro _ ⟨⟩; exact h

theorem OptP.noneI {α : Type} {P : α → Prop} : OptP P Option.none := by rintro _ ⟨⟩

theorem OptP.failI {α : Type} {P : α → Prop} : OptP P (failure : Option α) := by rintro _ ⟨⟩

theorem OptP.bindI {α β : Type} {P : β → Prop} {o : Option α} {f : α → Option β}
    (h : ∀ a, o = some a → OptP P (f a)) : OptP P (o >>= f) := by
  intro x hx
  cases ho : o with
  | none => rw [ho] at hx; cases hx
  | some a => rw [ho] at hx; exact h a ho x hx

theorem OptP.bindI' {α β : Type} {P : β → Prop} {o : Option α} {f : α → Option β}
    (h : ∀ a, o = some a → OptP P (f a)) : OptP P (o.bind f) := OptP.bindI h

theorem OptP.mapI {α β : Type} {P : β → Prop} {o : Option α} {f : α → β}
    (h : ∀ a, o = some a → P (f a)) : OptP P (f <$> o) := by
  intro x hx
  cases ho : o with
  | none => rw [ho] at hx; cases hx
  | some a => rw [ho] at hx; cases hx; exact h a ho

theorem OptP.mapI' {α β : Type} {P : β → Prop} {o : Option α} {f : α → β}
    (h : ∀ a, o = some a → P (f a)) : OptP P (o.map f) := OptP.mapI h

theorem OptP.branch {α : Type} {P : α → Prop} (c : Prop) [Decidable c] (y n : Option α)
    (hy : OptP P y) (hn : OptP P n) : OptP P (if c then y else n) := by
  split <;> assumption

theorem OptP.guardI {P : Unit → Prop} (c : Prop) [Decidable c] (h : P ()) : OptP P (_root_.guard c) := by
  intro x hx
  unfold _root_.guard at hx
  split at hx
  · cases hx; exact h
  · cases hx

theorem ExP.ret {ε α : Type} {P : α → Prop} {x : α} (h : P x) : ExP P (pure x : Except ε α) := by
  rintro _ ⟨⟩; exact h

theorem ExP.okI {ε α : Type} {P : α → Prop} {x : α} (h : P x) : ExP P (.ok x : Except ε α) := by
  rintro _ ⟨⟩; exact h

theorem ExP.errorI {ε α : Type} {P : α → Prop} {err : ε} : ExP P (.error err : Except ε α) := by
  rintro _ ⟨⟩

theorem ExP.throwI {ε α : Type} {P : α → Prop} {err : ε} : ExP P (MonadExcept.throw err : Except ε α) := by
  rintro _ ⟨⟩

theorem ExP.bindI {ε α β : Type} {P : β → Prop} {e : Except ε α} {f : α → Except ε β}
    (h : ∀ a, e = .ok a → ExP P (f a)) : ExP P (e >>= f) := by
  intro x hx
  cases he : e with
  | error err => rw [he] at hx; cases hx
  | ok a => rw [he] at hx; exact h a he x hx

theorem ExP.mapI {ε α β : Type} {P : β → Prop} {e : Except ε α} {f : α → β}
    (h : ∀ a, e = .ok a → P (f a)) : ExP P (f <$> e) := by
  intro x hx
  cases he : e with
  | error err => rw [he] at hx; cases hx
  | ok a => rw [he] at hx; cases hx; exact h a he

theorem ExP.branch {ε α : Type} {P : α → Prop} (c : Prop) [Decidable c] (y n : Except ε α)
    (hy : ExP P y) (hn : ExP P n) : ExP P (if c then y else n) := by
  split <;> assumption

/-! ## The `ctwalk` step -/

/-- Lemmas a relation proves for whole subroutines: `macro_rules | `(tactic| ctwalk_lemma) => ...`. -/
syntax "ctwalk_lemma" : tactic
macro_rules | `(tactic| ctwalk_lemma) => `(tactic| fail "no subroutine lemma")

/-- Closes `R k u` for a kernel update: `macro_rules | `(tactic| ctwalk_leaf) => ...`. -/
syntax "ctwalk_leaf" : tactic
macro_rules | `(tactic| ctwalk_leaf) => `(tactic| fail "no leaf lemma")

open Lean Meta Elab Tactic in
/-- Close `R k u` from a hypothesis `R k x` and a leaf lemma for `R x u`. The latest hypothesis is
tried first (the original tries the earliest first): `x` is then the kernel the walk has reached,
and a leaf from an earlier kernel is tried only when that fails. -/
elab "ctwalk_trans" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    for d in (← getLCtx).foldl (fun acc d => d :: acc) [] do
      if d.isImplementationDetail then continue
      let s ← saveState
      try
        let h ← Term.exprToSyntax d.toExpr
        evalTactic (← `(tactic| (refine Pre.trans $h ?_; ctwalk_leaf)))
        if (← getGoals).isEmpty then return
        s.restore
      catch _ => s.restore
    throwError "ctwalk_trans: no hypothesis and leaf lemma close the goal"

open Lean Meta in
/-- The constant to unfold to make progress on `e`: its head, or, below a structure projection,
the head of the projected structure. -/
def headToUnfold (e : Expr) (fuel : Nat := 1000000) : MetaM Name := do
  let fuel + 1 := fuel | throwError "headToUnfold: fuel exhausted"
  let e := e.consumeMData
  match e.getAppFn with
  | .const n _ =>
    if let some info ← getProjectionFnInfo? n then
      let args := e.getAppArgs
      if h : info.numParams < args.size then headToUnfold (fuel := fuel) args[info.numParams]
      else throwError "headToUnfold: unapplied projection {n}"
    else return n
  | .proj _ _ s => headToUnfold (fuel := fuel) s
  | .mdata _ b => headToUnfold (fuel := fuel) b
  | _ => throwError "headToUnfold: no head constant in {e}"
termination_by structural fuel

/-- Monad primitives the walk has lemmas for, never unfolded. -/
def walkPrimitives : List Lean.Name :=
  [``Bind.bind, ``Pure.pure, ``MonadState.get, ``MonadStateOf.get, ``getThe, ``set,
    ``MonadStateOf.set, ``modify, ``modifyGet, ``throw, ``MonadExcept.throw,
    ``MonadExceptOf.throw, ``throwThe, ``ite, ``dite, ``Functor.map, ``SeqRight.seqRight,
    ``SeqLeft.seqLeft, ``liftM, ``ForIn.forIn, ``Syscalls.modifyKernel,
    ``Syscalls.setKernel, ``growingStacks, ``readAnswer, ``Option.bind, ``Option.map,
    ``guard, ``failure, ``Option.some, ``Option.none, ``Except.ok, ``Except.error]

open Lean Meta Elab Tactic in
/-- Unfold the definition at the head of the goal's last argument: the operation of a
`From R k op` goal, or the target kernel of a leaf `R k u`. -/
elab "ctunfold" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let t ← whnfR (← instantiateMVars (← goal.getType))
    unless t.isApp do throwError "ctunfold: goal is not an application"
    let name ← headToUnfold t.appArg!
    if walkPrimitives.contains name then throwError "ctunfold: primitive {name}"
    if ← isRecursiveDefinition name then
      throwError "ctunfold: {name} is recursive; it needs its own lemma"
    let g ← unfoldTarget goal name
    replaceMainGoal [g]

open Lean Meta Elab Tactic in
/-- For a goal about a value `x` that a hypothesis `h : e = some x` (or `e = .ok x`) produced,
turn it into `OptP P e` (or `ExP P e`), which walks `e`. -/
elab "cteq_route" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      let some (_, lhs, rhs) := ty.eq? | continue
      -- only an equation about the leaf's source kernel can relate it to the produced value
      if tgt.getAppNumArgs ≥ 2 then
        let a := tgt.appFn!.appArg!
        unless (lhs.find? (· == a)).isSome do continue
      let opt := rhs.isAppOfArity ``Option.some 2
      let ex := rhs.isAppOfArity ``Except.ok 3
      unless opt || ex do continue
      let x := rhs.appArg!
      let fvs := (collectFVars {} x).fvarIds.filter (fun f => tgt.containsFVar f)
      if fvs.isEmpty then continue
      let s ← saveState
      try
        let h ← Term.exprToSyntax d.toExpr
        if x.isFVar then
          let P ← mkLambdaFVars #[x] tgt
          let Ps ← Term.exprToSyntax P
          if opt then
            evalTactic (← `(tactic| refine Walk.OptP.elim (P := $Ps) $h ?_))
          else
            evalTactic (← `(tactic| refine Walk.ExP.elim (P := $Ps) $h ?_))
        else
          let xs := fvs.map mkFVar
          let P ← withLocalDeclD `y (← inferType x) fun y => do
            let body ← mkForallFVars xs (← mkArrow (← mkEq y x) tgt)
            mkLambdaFVars #[y] body
          let Ps ← Term.exprToSyntax P
          let args ← xs.mapM fun v => Term.exprToSyntax v
          if opt then
            evalTactic (← `(tactic| refine (Walk.OptP.elim (P := $Ps) $h ?_) $args* rfl))
          else
            evalTactic (← `(tactic| refine (Walk.ExP.elim (P := $Ps) $h ?_) $args* rfl))
        return
      catch _ => s.restore
    throwError "cteq_route: no equation produces a value in the goal"

open Lean Meta Elab Tactic in
/-- Unfold the definition at the head of the left side of an equation goal. -/
elab "ctunfold_lhs" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let t ← whnfR (← instantiateMVars (← goal.getType))
    let some (_, lhs, _) := t.eq? | throwError "ctunfold_lhs: not an equation"
    let name ← headToUnfold lhs
    if walkPrimitives.contains name then throwError "ctunfold_lhs: primitive {name}"
    if ← isRecursiveDefinition name then
      throwError "ctunfold_lhs: {name} is recursive; it needs its own lemma"
    let g ← unfoldTarget goal name
    replaceMainGoal [g]

open Lean Meta Elab Tactic in
/-- For a leaf `R a u` where `u` updates another kernel `m`, split it as `R a m` and `R m u`. -/
elab "ctktrans" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let t ← whnfR (← instantiateMVars (← goal.getType))
    unless t.getAppNumArgs ≥ 2 do throwError "ctktrans: not a relation"
    let a := t.appFn!.appArg!
    let u := t.appArg!
    let kd := mkConst ``LinuxUser.KernelData
    for m in u.getAppArgs do
      if m == a then continue
      unless ← isDefEq (← inferType m) kd do continue
      if m.isMVar then continue
      let s ← saveState
      try
        let ms ← Term.exprToSyntax m
        evalTactic (← `(tactic| refine Pre.trans (b := $ms) ?_ ?_))
        return
      catch _ => s.restore
    throwError "ctktrans: no inner kernel"

/-- One structural step of a walk over an `Option` or `Except` computation. -/
macro "ctowalk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply Walk.OptP.noneI
  | with_reducible apply Walk.OptP.failI
  | with_reducible refine Walk.OptP.ret ?_
  | with_reducible refine Walk.OptP.someI ?_
  | with_reducible refine Walk.OptP.bindI (fun _ _ => ?_)
  | with_reducible refine Walk.OptP.bindI' (fun _ _ => ?_)
  | with_reducible refine Walk.OptP.mapI (fun _ _ => ?_)
  | with_reducible refine Walk.OptP.mapI' (fun _ _ => ?_)
  | with_reducible refine Walk.OptP.guardI _ ?_
  | with_reducible apply Walk.OptP.branch
  | with_reducible apply Walk.ExP.errorI
  | with_reducible apply Walk.ExP.throwI
  | with_reducible refine Walk.ExP.ret ?_
  | with_reducible refine Walk.ExP.okI ?_
  | with_reducible refine Walk.ExP.bindI (fun _ _ => ?_)
  | with_reducible refine Walk.ExP.mapI (fun _ _ => ?_)
  | with_reducible apply Walk.ExP.branch)

/-- One structural step of a walk. -/
macro "ctwalk" : tactic => `(tactic| (try dsimp only) <;> first
  | peel_jp
  | use_jp
  | ctwalk_lemma
  | with_reducible exact Walk.From.get
  | with_reducible exact Walk.From.answer
  | with_reducible apply Walk.From.ret
  | with_reducible apply Walk.From.stop
  | with_reducible apply Walk.From.liftM
  | with_reducible refine Walk.From.liftM_bind _ _ (fun _ _ => ?_)
  | with_reducible refine Walk.From.getContext _ (fun _ _ => ?_)
  | with_reducible refine Walk.From.seq ?_ (fun _ => ?_)
  | with_reducible apply Walk.From.branch
  | with_reducible refine Walk.From.dbranch _ _ _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine Walk.From.map _ ?_
  | with_reducible refine Walk.From.mapConst _ ?_
  | with_reducible refine Walk.From.seqRight ?_ ?_
  | with_reducible refine Walk.From.seqLeft ?_ ?_
  | with_reducible refine Walk.From.growing' ?_ (fun _ _ _ _ _ _ => ?_)
  | with_reducible refine Walk.From.forIn _ _ _ (fun _ _ => ?_)
  | with_reducible refine Walk.From.foldlM _ _ _ (fun _ _ => ?_)
  | with_reducible refine Walk.From.mapM _ _ (fun _ => ?_)
  | with_reducible refine Walk.From.forM _ _ (fun _ => ?_)
  | ((with_reducible refine Walk.From.modifyKernel _ (fun _ => ?_)); ctwalk_leaf; done)
  | ((with_reducible refine Walk.From.setKernel ?_); ctwalk_trans)
  | ((with_reducible refine Walk.From.set _ ?_); ctwalk_trans)
  | ((with_reducible refine Walk.From.modifyCtx _ (fun _ _ => ?_)); ctwalk_trans)
  | ((with_reducible refine Walk.From.modifyGetCtx _ (fun _ _ => ?_)); ctwalk_trans)
  | split
  | ctwalk_leaf
  | ctunfold)

end Walk
end ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
