import ProvableZdr.Gate.Contracts.Attempt.Request

/-! The monitor invariant across `observe`, and on every trace. -/
namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

theorem inv_bind_forIn {P : Monitor → Prop} {α : Type} (L : List α) (init : Monitor) (body : α → Monitor → Id (ForInStep Monitor))
    (k : Monitor → Id Monitor) (h0 : P init) (hb : ∀ x b, P b → P (ForInStep.value (body x b)))
    (hk : ∀ b, P b → P (k b)) : P (bind (forIn L init body) k) :=
  hk _ (inv_forIn L init body h0 hb)

/-- A `do` join point without a state argument: prove its body once. -/
theorem inv_have_jp0 {P : Monitor → Prop} {v : PUnit → Id Monitor} {body : (PUnit → Id Monitor) → Id Monitor}
    (hv : ∀ r, P (v r)) (hb : ∀ J : PUnit → Id Monitor, (∀ r, P (J r)) → P (body J)) :
    P (have J := v; body J) := hb v hv

/-- A `do` join point taking the monitor. -/
theorem inv_have_jp1 {P : Monitor → Prop} {v : PUnit → Monitor → Id Monitor} {body : (PUnit → Monitor → Id Monitor) → Id Monitor}
    (hv : ∀ r b, P b → P (v r b))
    (hb : ∀ J : PUnit → Monitor → Id Monitor, (∀ r b, P b → P (J r b)) → P (body J)) :
    P (have J := v; body J) := hb v hv

theorem inv_have {P : Monitor → Prop} {β : Sort _} {v : β} {body : β → Id Monitor} (hb : P (body v)) : P (have x := v; body x) := hb

open Lean Meta Elab Tactic in
/-- On a goal `P (have x := v; b)`, apply the matching `have` lemma with `v` and `b` given
explicitly. A join point (a function into the monitor) gets its own obligation; any other
binding is substituted. Fails on every other goal, so it can be repeated. -/
elab "inv_have_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let .app pred arg := tgt | throwError "inv_have_step: expected a monitor predicate"
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "inv_have_step: not a have"
  let vty ← whnfR (← inferType v)
  let lemma ← match vty with
    | .forallE _ _ (.forallE _ _ _ _) _ => pure ``inv_have_jp1
    | .forallE _ _ _ _ => pure ``inv_have_jp0
    | _ => pure ``inv_have
  let e ← if lemma == ``inv_have then mkAppOptM lemma #[some pred, none, some v, some body]
    else mkAppOptM lemma #[some pred, some v, some body]
  let gs ← g.apply e
  replaceMainGoal gs

theorem inv_ite {P : Monitor → Prop} {c : Prop} [Decidable c] {t e : Id Monitor} (ht : c → P t) (he : ¬c → P e) :
    P (if c then t else e) := by
  by_cases h : c
  · rw [if_pos h]; exact ht h
  · rw [if_neg h]; exact he h

open Lean Meta Elab Tactic in
/-- On a goal `P (if c then t else e)`, split on `c` without simplifying the branches. -/
elab "inv_ite_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let .app pred arg := tgt | throwError "inv_ite_step: expected a monitor predicate"
  unless arg.isAppOfArity ``ite 5 do throwError "inv_ite_step: not an if"
  let e ← mkAppOptM ``inv_ite #[some pred, some (arg.getArg! 1), some (arg.getArg! 2), some (arg.getArg! 3), some (arg.getArg! 4)]
  replaceMainGoal (← g.apply e)

theorem inv_pure {P : Monitor → Prop} {x : Monitor} (h : P x) : P (pure x : Id Monitor) := h

open Lean Meta Elab Tactic in
/-- On a goal `P (pure x)`, continue with `P x`. -/
elab "inv_pure_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let .app pred arg := tgt | throwError "inv_pure_step: expected a monitor predicate"
  unless arg.isAppOfArity ``Pure.pure 4 do throwError "inv_pure_step: not pure"
  let e ← mkAppOptM ``inv_pure #[some pred, some (arg.getArg! 3)]
  replaceMainGoal (← g.apply e)

set_option maxHeartbeats 4000000 in
/-- Every monitor step keeps the invariant. -/
theorem MInv.observe {model : Model} {a : Monitor} {e : Edge} (h : MInv a) : MInv (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  -- Remove `Id.run` by delta only: unifying through it would zeta-inline every join point.
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals try (exact hb)
    all_goals try (exact hb.congr rfl rfl rfl)
    all_goals try (exact hb.acceptBytes _)
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact MInv.feed_harmless (input := .nsm raw) hb' trivial
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | (exact hb)
          | (exact hb.congr rfl rfl rfl)
          | (exact hb.feed_harmless trivial)
          | (exact MInv.feed_harmless (MInv.congr hb rfl rfl rfl) trivial)
          | (exact MInv.feed_harmless (MInv.congr (MInv.feed_harmless (input := .fatal) hb trivial) rfl rfl rfl) trivial)
          | (exact hb.fileStep)
          | (apply MInv.requestStep hb <;> assumption)
          | (apply_assumption)
          | skip
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.congr rfl rfl rfl)
      · exact hJ _ _ hb

theorem monitor_inv (model : Model) (tr : Trace) : MInv (monitor model tr) := by
  unfold monitor
  suffices step : ∀ (es : List Edge) (a : Monitor), MInv a →
      MInv (es.foldl (fun a e => {(observe model a e) with pos := a.pos + 1}) a) from step _ _ empty_inv
  intro es
  induction es with
  | nil => intro a h; exact h
  | cons e rest ih => intro a h; exact ih _ ((h.observe (model := model) (e := e)).congr rfl rfl rfl)

end ProvableZdr.Gate.Contracts.Attempt
