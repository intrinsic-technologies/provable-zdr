import Lean

/-!
# Sorry-leaf audit

`#sorry_leaves c₁ c₂ …` walks the constants each `cᵢ` reaches (types and values)
and prints, per root, the user-level declarations whose own body mentions
`sorryAx` (the open leaves) and the axioms reached. The kernel has checked every
other step between the root and those leaves.
-/

namespace ZdrSkeleton
open Lean Elab Command

/-- Strip compiler-generated suffixes (`_proof_3`, `match_1`, `eq_2`, …). Structural on `n`. -/
def userName (n : Name) : Name :=
  match n with
  | .str p s =>
    if s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_" then
      userName p
    else n
  | .num p _ => userName p
  | .anonymous => n

def closure (env : Environment) (root : Name) : NameSet × NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[root]
  let mut leaves : NameSet := {}
  let mut axioms : NameSet := {}
  while 0 < stack.size do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | continue
    if ci matches .axiomInfo _ then
      axioms := axioms.insert n
    let used := ci.getUsedConstantsAsSet
    if used.contains ``sorryAx then
      leaves := leaves.insert (userName n)
    for c in used do
      unless visited.contains c do stack := stack.push c
  return (leaves, axioms)

syntax (name := sorryLeaves) "#sorry_leaves " ident+ : command

@[command_elab sorryLeaves] def elabSorryLeaves : CommandElab := fun stx => do
  let env ← getEnv
  for id in stx[1].getArgs do
    let n ← liftCoreM <| realizeGlobalConstNoOverload id
    let (leaves, axioms) := closure env n
    let ls := leaves.toList.map toString |>.toArray.qsort (· < ·)
    let ax := axioms.toList.filter (· != ``sorryAx) |>.map toString |>.toArray.qsort (· < ·)
    logInfo m!"LEAVES {n} {ls.size} | axioms {ax.toList}\n{String.intercalate "\n" (ls.toList.map ("  " ++ ·))}"

/-- Memoised: does `n` reach `sorryAx`? Each call records `n` before it recurses, so the
walk is at most as deep as the environment has constants, far below the default `fuel`.
Running out of fuel is an error, never an answer. -/
def reachesSorry (env : Environment) (n : Name) (fuel : Nat := 100000000) :
    StateT (Std.HashMap Name Bool) (Except String) Bool := do
  match fuel with
  | 0 => throw "reachesSorry: fuel exhausted"
  | fuel + 1 =>
    if let some r := (← get).get? n then return r
    modify (·.insert n false)
    let some ci := env.find? n | return false
    let used := ci.getUsedConstantsAsSet
    let mut r := used.contains ``sorryAx
    unless r do
      for c in used do
        if ← reachesSorry env c fuel then r := true; break
    modify (·.insert n r)
    return r

syntax (name := sorryDeps) "#sorry_deps " ident+ : command

/-- For each root, the constants it uses directly that reach `sorryAx`. -/
@[command_elab sorryDeps] def elabSorryDeps : CommandElab := fun stx => do
  let env ← getEnv
  for id in stx[1].getArgs do
    let n ← liftCoreM <| realizeGlobalConstNoOverload id
    let some ci := env.find? n | continue
    let used := ci.getUsedConstantsAsSet.toList
    let (bad, _) ← match (used.filterM (reachesSorry env ·)).run {} with
      | .ok result => pure result
      | .error err => throwError err
    logInfo m!"DEPS {n}: {bad}"

end ZdrSkeleton
