import ProvableZdr.Gate.Proof.Sub.GenModel.CtxWalk

/-!
# Applying a generated ctx-frame theorem at concrete instances

The `CtxWalk` copy of `Apply.lean`. `gmctx_apply c` closes a goal `PRel E r t src` (or `SRel`), where `src` unfolds to an application
of the generated helper whose theorem is `c` (`Pair.<helper>` or `PairD.<helper>`): it applies `c`
at the instances in `src` and the relation `E`, and leaves one goal for each hook law, named after
the hook. `gmctx_hook` then closes the hook goals that the walker proves.
-/

namespace ProvableZdr.Gate.Proof.Sub.GenModel

open LinuxUserProofs.Generated

open Lean Meta Elab Tactic
open ProvableZdr.Gate.Proof.Sub.GenModel.CtxWalk

/-- The helper a generated theorem is about: `LinuxUserProofs.Generated.<family>.<helper>`. -/
private def ctxHelperOf (lemma : Name) : MetaM Name := do
  match lemma.components with
  | `LinuxUserProofs :: `Generated :: _ :: rest@(_ :: _) =>
    return rest.foldl (· ++ ·) .anonymous
  | _ => throwError "gmpair_apply: {lemma} is not a generated theorem"

elab "gmctx_apply " c:ident : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless isRelApp ty && ty.getAppNumArgs == 7 do
    throwError "gmpair_apply: the goal is not PRel or SRel:{indentExpr ty}"
  let E := ty.getArg! 3
  let lemma ← realizeGlobalConstNoOverloadWithInfo c
  let helper ← ctxHelperOf lemma
  let mut src := ty.getArg! 6
  for _ in [:16] do
    src ← zetaReduce src
    if src.isAppOf helper then break
    let some s ← unfoldDefinition? src | break
    src := s
  unless src.isAppOf helper do throwError "gmpair_apply: the computation is not {helper}"
  -- a frame theorem has no relation argument (its parameter is a constant); an external or trap
  -- frame theorem takes its predicate
  let base := mkAppN (← mkConstWithFreshMVarLevels lemma) src.getAppArgs
  -- a store frame theorem takes the parameter record whose `I` is the predicate
  let store ← storeMode
  if store && !E.isAppOfArity ``LinuxUserProofs.Generated.Store.Param.I 2 then
    throwError "gmpair_apply: the predicate is not the `I` of a parameter record:{indentExpr E}"
  let app := if (← frameRef.get).any (fun m => !isExtMarker m.1) then base
    else if store then mkApp base E.appArg! else mkApp base E
  let (mvs, _, concl) ← forallMetaTelescope (← inferType app)
  unless ← isDefEq concl ty do
    throwError "gmpair_apply: {c} concludes{indentExpr concl}\nnot{indentExpr ty}"
  g.assign (mkAppN app mvs)
  let mut goals := #[]
  for m in mvs do
    let m := m.mvarId!
    unless ← m.isAssigned do
      goals := goals.push m
  replaceMainGoal goals.toList

end ProvableZdr.Gate.Proof.Sub.GenModel
