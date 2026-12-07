import Lean
import ProvableZdr.Gate.Proof.Skeleton.ZdrInstance
import ProvableZdr.Gate.Proof.Skeleton.FaithfulInstance

/-!
# Gate trust check

Checks every constant of every module in the import closure of
`ProvableZdr.Gate.Proof.Skeleton.ZdrInstance` and
`ProvableZdr.Gate.Proof.Skeleton.FaithfulInstance` whose name starts with
`ProvableZdr.Gate`, `P256`, `Hkdf`, `AesGcm`, `Crypto`, `Standards`, or `ProvableZdr.Gate.TraceProofs`.
Every such constant may depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Uses Lean's stored per-module dependency data via `Lean.collectAxioms`.
Prints one line per failing constant and one summary line `GATE-AXIOMS checked=<n> bad=<k>`,
failing if `k > 0`.
-/

namespace GateTrustCheck
open Lean Elab Command

def isCheckedMod (mod : Name) : Bool :=
  (`ProvableZdr.Gate).isPrefixOf mod ||
  (`P256).isPrefixOf mod ||
  (`Hkdf).isPrefixOf mod ||
  (`AesGcm).isPrefixOf mod ||
  (`Crypto).isPrefixOf mod ||
  (`Standards).isPrefixOf mod ||
  (`ProvableZdr.Gate.TraceProofs).isPrefixOf mod

def isAllowed (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

def checkEnv : CommandElabM Unit := do
  let env ← getEnv
  for r in #[`ProvableZdr.Gate.Proof.ZdrInstance.zdr, `ProvableZdr.Gate.Proof.FaithfulInstance.faithful] do
    unless env.contains r do
      throwError "missing top theorem {r}"
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  let mut checked : Nat := 0
  let mut bad : Array (Name × Name × Array Name) := #[]
  for i in [0:modNames.size] do
    let mod := modNames[i]!
    unless isCheckedMod mod do continue
    let data := modData[i]!
    for name in data.constNames do
      match env.getModuleIdxFor? name with
      | some midx =>
        if midx.toNat != i then continue
      | none => continue
      checked := checked + 1
      let deps ← Lean.collectAxioms name
      unless deps.all isAllowed do
        let extra := deps.filter fun d => !isAllowed d
        bad := bad.push (name, mod, extra)
  if isCheckedMod env.header.mainModule then
    let mod := env.header.mainModule
    for (name, _) in env.constants.map₂.toList do
      checked := checked + 1
      let deps ← Lean.collectAxioms name
      unless deps.all isAllowed do
        let extra := deps.filter fun d => !isAllowed d
        bad := bad.push (name, mod, extra)
  for (name, mod, extra) in bad do
    logInfo m!"GATE-AXIOMS-BAD {name} ({mod}): {extra.toList}"
  logInfo m!"GATE-AXIOMS checked={checked} bad={bad.size}"
  if bad.size > 0 then
    throwError "gate trust check failed: {bad.size} bad constant(s)"

end GateTrustCheck

#eval GateTrustCheck.checkEnv
