import ProvableZdr.Gate.Proof.Skeleton.Audit
import ProvableZdr.Gate.Proof.Skeleton.ZdrInstance
import ProvableZdr.Gate.Proof.Skeleton.FaithfulInstance

/-!
# Leaf audit of the two top theorems

No module imports this one, so `Skeleton.Audit` stays outside the closures of `ZdrInstance` and
`FaithfulInstance`, and their build never waits for the walk. proofs/build.sh builds it as its
own step, checks the line below, and runs the same command on a throwaway theorem with an
open leaf (the self-test, a file outside the source tree).

`#gate_leaves c₁ c₂ …` walks the constants that the `cᵢ` reach together (types and values),
visiting each constant once, and prints one line in the form of `#sorry_leaves`:
`LEAVES c₁,c₂,… N | axioms [...] | visited K`, then the user-level declarations whose own body
mentions `sorryAx`, one per line. `N = 0` with exactly `Classical.choice`, `Quot.sound` and
`propext` is the release condition.
-/

namespace ProvableZdr.Gate.Proof.InstanceAudit
open Lean Elab Command

/-- One walk from all `roots`: the `sorryAx` leaves (by user name), the axioms reached, and the
number of constants visited. -/
def closureMerged (env : Environment) (roots : Array Name) : NameSet × NameSet × Nat := Id.run do
  let mut visited : NameSet := {}
  let mut stack : Array Name := roots
  let mut leaves : NameSet := {}
  let mut axioms : NameSet := {}
  let mut count : Nat := 0
  while 0 < stack.size do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    count := count + 1
    let some ci := env.find? n | continue
    if ci matches .axiomInfo _ then
      axioms := axioms.insert n
    let used := ci.getUsedConstantsAsSet
    if used.contains ``sorryAx then
      leaves := leaves.insert (ZdrSkeleton.userName n)
    for c in used do
      unless visited.contains c do stack := stack.push c
  return (leaves, axioms, count)

syntax (name := gateLeaves) "#gate_leaves " ident+ : command

@[command_elab gateLeaves] def elabGateLeaves : CommandElab := fun stx => do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for id in stx[1].getArgs do
    roots := roots.push (← liftCoreM <| realizeGlobalConstNoOverload id)
  let (leaves, axioms, count) := closureMerged env roots
  let ls := leaves.toList.map toString |>.toArray.qsort (· < ·)
  let ax := axioms.toList.filter (· != ``sorryAx) |>.map toString |>.toArray.qsort (· < ·)
  let names := ",".intercalate (roots.toList.map toString)
  logInfo m!"LEAVES {names} {ls.size} | axioms {ax.toList} | visited {count}\n{"\n".intercalate (ls.toList.map ("  " ++ ·))}"

end ProvableZdr.Gate.Proof.InstanceAudit

#gate_leaves ProvableZdr.Gate.Proof.ZdrInstance.zdr ProvableZdr.Gate.Proof.FaithfulInstance.faithful
