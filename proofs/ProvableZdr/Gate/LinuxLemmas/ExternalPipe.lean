import Lean.Elab.Tactic
import LinuxUserProofs.VM.ExternalPipe

/-! # `Decision.externalPipeEnd` never yields a successor (lean-x86)

lean-x86 adds a scheduler decision, `Decision.externalPipeEnd id`: a process outside the
model acts on a pipe read end it holds. `Engine.step` runs `Syscalls.externalPipeEnd id`, which
throws `.input .invalid` when pipe `id` is absent or has no outside reader, and otherwise stops at an
environment gap (`Syscalls.Pipe.unmodeledExternalEvent`). So in every state the decision rejects or
gaps; it never yields a successor (`LinuxUserProofs.engine_externalPipeEnd_ne_next`). No assumption
about the gate's pipes is needed.

Consequences for the gate: no accepted step, `Reached` history, admitted edge list or trace edge
carries an `externalPipeEnd` decision, and the decision changes no state. An exhaustive split on an
accepted decision closes the new arm by contradiction with the accepted step:
- `externalPipeEnd_elim step` closes any goal from `step : Engine.step p s (.externalPipeEnd id) =
  .next u es`;
- the `external_pipe_end` tactic finds such a step in the context (also through `d = .externalPipeEnd
  id` equations, after `subst_vars`) and closes the goal with it. A split arm reads
  `| externalPipeEnd _ => external_pipe_end`. -/

namespace ProvableZdr.Gate.LinuxLemmas
open LinuxUser

/-- An outside pipe-end action never yields a successor. -/
theorem externalPipeEnd_ne_next {p : Machine.Platform} {s u : KernelState} {id : PipeId}
    {es : List Event} : Engine.step p s (.externalPipeEnd id) ≠ .next u es :=
  LinuxUserProofs.engine_externalPipeEnd_ne_next

/-- An accepted outside pipe-end action is impossible. -/
theorem externalPipeEnd_false {p : Machine.Platform} {s u : KernelState} {id : PipeId}
    {es : List Event} (step : Engine.step p s (.externalPipeEnd id) = .next u es) : False :=
  externalPipeEnd_ne_next step

/-- Close any goal from an accepted outside pipe-end action. -/
def externalPipeEnd_elim {α : Sort _} {p : Machine.Platform} {s u : KernelState} {id : PipeId}
    {es : List Event} (step : Engine.step p s (.externalPipeEnd id) = .next u es) : α :=
  (externalPipeEnd_false step).elim

/-- What an outside pipe-end action does: it rejects (PID 1 is idle with a pending child notice, or
the pipe is absent or has no outside reader), or it stops at the environment gap
`Syscalls.Pipe.unmodeledExternalEvent`. -/
theorem externalPipeEnd_result {p : Machine.Platform} {s : KernelState} {id : PipeId} :
    Engine.step p s (.externalPipeEnd id) = .reject ∨
      Engine.step p s (.externalPipeEnd id) = .gap (.environment Syscalls.Pipe.unmodeledExternalEvent) := by
  by_cases idle : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
  · left
    simp [Engine.step, idle]
  · simp only [Engine.step, idle]
    unfold Syscalls.run Syscalls.runOutcome Syscalls.externalPipeEnd Syscalls.Pipe.deliverExternal
    cases found : s.external.pipe? id with
    | none =>
      left
      simp [StateT.run_bind, StateT.run_get, found, Step.Result.ofStop]
      all_goals rfl
    | some pipe =>
      by_cases readers : pipe.externalReaders = 0
      · left
        simp [StateT.run_bind, StateT.run_get, found, readers, Step.Result.ofStop]
        all_goals rfl
      · right
        simp [StateT.run_bind, StateT.run_get, found, readers, Step.Result.ofStop]
        all_goals rfl

/-- Any property of a step result that holds of a rejection and of every environment gap holds of
an outside pipe-end action. As an eliminator it abstracts `Engine.step p s (.externalPipeEnd id)`
in the goal, so a `match` on that result (`GateCase.Quiet`, `SafeResult`, `DecisionCoverage.kernel`)
closes with `externalPipeEnd_match P s id trivial fun _ => rfl` once the definition is unfolded. -/
@[elab_as_elim]
theorem externalPipeEnd_match {motive : Step.Result → Prop} (p : Machine.Platform) (s : KernelState)
    (id : PipeId) (reject : motive .reject) (gap : ∀ what, motive (.gap (.environment what))) :
    motive (Engine.step p s (.externalPipeEnd id)) := by
  rcases externalPipeEnd_result (p := p) (s := s) (id := id) with r | r <;> rw [r]
  · exact reject
  · exact gap _

section Tactic
open Lean Meta Elab Tactic

/-- The accepted steps in the local context: proofs of `Engine.step p s d = .next u es` (or the
symmetric equation), each with its decision `d`. `Engine.step` takes the platform, the state, the
decision and the accelerators (a default argument). A hypothesis whose type unfolds to such an
equation by reducible definitions counts as well. -/
private def acceptedSteps : MetaM (Array (Expr × Expr)) := do
  let mut out := #[]
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars ld.type)
    let some (_, lhs, rhs) := ty.eq? | continue
    let h ← mkExpectedTypeHint ld.toExpr ty
    if lhs.isAppOfArity ``Engine.step 4 && rhs.isAppOfArity ``Step.Result.next 2 then
      out := out.push (h, lhs.getArg! 2)
    else if rhs.isAppOfArity ``Engine.step 4 && lhs.isAppOfArity ``Step.Result.next 2 then
      out := out.push (← mkEqSymm h, rhs.getArg! 2)
  return out

/-- Equations `d = .externalPipeEnd id` (or symmetric) in the local context, as `(d, proof)`. -/
private def pipeEndEquations : MetaM (Array (Expr × Expr)) := do
  let mut out := #[]
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    let ty ← instantiateMVars ld.type
    let some (_, lhs, rhs) := ty.eq? | continue
    if rhs.isAppOfArity ``Decision.externalPipeEnd 1 then
      out := out.push (lhs, ld.toExpr)
    else if lhs.isAppOfArity ``Decision.externalPipeEnd 1 then
      out := out.push (rhs, ← mkEqSymm ld.toExpr)
  return out

/-- A proof of `False` from an accepted outside pipe-end action in the local context. -/
private def pipeEndFalse? : MetaM (Option Expr) := do
  let steps ← acceptedSteps
  for (h, _) in steps do
    if let some pf ← observing? (mkAppM ``externalPipeEnd_false #[h]) then
      return some pf
  let eqs ← pipeEndEquations
  for (h, d) in steps do
    for (d', c) in eqs do
      unless ← withNewMCtxDepth (isDefEq d d') do continue
      let hty ← inferType h
      let abst ← kabstract hty d
      unless abst.hasLooseBVars do continue
      let motive := Expr.lam `d (mkConst ``Decision) abst .default
      let some pf ← observing? (do
          let moved ← mkEqNDRec motive h c
          mkAppM ``externalPipeEnd_false #[moved]) | continue
      return some pf
  return none

/-- Close the goal from an accepted outside pipe-end action in the context
(`Engine.step p s (.externalPipeEnd id) = .next u es`, possibly through an equation
`d = .externalPipeEnd id`). Such a step does not exist (`externalPipeEnd_ne_next`). -/
elab "external_pipe_end" : tactic => do
  let close : TacticM Bool := withMainContext do
    let some pf ← pipeEndFalse? | return false
    let goal ← getMainGoal
    goal.assign (← mkFalseElim (← goal.getType) pf)
    replaceMainGoal []
    return true
  if ← close then return
  evalTactic (← `(tactic| try subst_vars))
  if ← close then return
  throwError "external_pipe_end: no accepted `Engine.step _ _ (.externalPipeEnd _) = .next _ _` in the context"

end Tactic

example {p : Machine.Platform} {s u : KernelState} {d : Decision} {es : List Event}
    (step : Engine.step p s d = .next u es) (id : PipeId) (hd : d = .externalPipeEnd id) : 1 = 2 := by
  external_pipe_end

example {p : Machine.Platform} {s u : KernelState} {d : Decision} {es : List Event}
    (step : Engine.step p s d = .next u es) : 1 = 2 ∨ True := by
  cases d with
  | externalPipeEnd _ => external_pipe_end
  | _ => exact .inr trivial

private abbrev Accepted (p : Machine.Platform) (s : KernelState) (d : Decision) (u : KernelState)
    (es : List Event) : Prop := Engine.step p s d = .next u es

example {p : Machine.Platform} {s u : KernelState} {es : List Event} (id : PipeId)
    (step : Accepted p s (.externalPipeEnd id) u es) : 1 = 2 := by
  external_pipe_end

example {p : Machine.Platform} {s u : KernelState} {es : List Event} {e : Nat → Decision}
    (step : Engine.step p s (e 0) = .next u es) (id : PipeId)
    (choice : e 0 = .externalPipeEnd id) : 1 = 2 := by
  external_pipe_end

end ProvableZdr.Gate.LinuxLemmas
