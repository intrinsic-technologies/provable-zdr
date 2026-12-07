import ProvableZdr.Llama2c.Main.Startup.Status
import Lean

/-! Replay the generated lockstep certificates for startup under the x87 frame.
Only the machine's step relation changes. The code bytes, lifted IR, register maps
and placements in the resulting theorem types are those of the original image. -/

namespace ProvableZdr.Llama2c.Main.Startup.Status.Replay
open Lean Meta Elab Command
open LinuxUserProofs X86Proofs X86Proofs.Lift

private def replaceNames (names : NameMap Name) (e : Expr) : Expr :=
  e.replace fun sub => do
    let .const n levels := sub | none
    return .const (← names.find? n) levels

/-- Certify an existing engine step from the generator's footprint. The direct
    branch certificates instead reduce their writes and flags to empty. -/
private def frameStep (e : Expr) : MetaM (Option Expr) := do
  let name := e.getAppFn.constName? |>.getD .anonymous
  let withFacts := name == ``engine_runsEffect_of_facts || name == ``engine_runsRep_of_facts
  let fromSpec := name == ``EngineSpec.run || e.getAppFn matches .proj ``EngineSpec 1 _
  unless withFacts || fromSpec || name == ``engine_runsEffect_models do return none
  let type ← inferType e
  unless type.isAppOf ``InstrMachine.RunsEffect do return none
  if withFacts || fromSpec then
    let facts ← if withFacts then do
      let i := if name == ``engine_runsRep_of_facts then 10 else 9
      let some facts := e.getAppArgs[i]? | throwError "missing footprint at {name}"
      pure facts
    else do
      let spec ← match e.getAppFn with
        | .proj _ _ s => pure s
        | _ => match e.getAppArgs[7]? with
          | some s => pure s
          | none => throwError "missing EngineSpec in {e}"
      mkAppM ``EngineSpec.facts #[spec]
    let factType ← inferType facts
    let some cs := factType.getAppArgs.back? | throwError "unexpected footprint type {factType} in {name}"
    let mem ← mkAppM ``Membership.mem #[cs, mkConst ``Component.fsw]
    let cc ← mkAppM ``Membership.mem #[cs, mkConst ``Component.fcc]
    let clear ← mkDecideProof (mkAnd (mkNot mem) (mkNot cc))
    return some (← mkAppM ``ofFacts #[facts, clear, e])
  let partialProof ← mkAppM ``ofBranch #[e]
  let makeRefl (goal : Expr) := forallTelescope goal fun vs body => do
    let some (_, lhs, _) := body.eq? | throwError "expected a branch equality, got {body}"
    mkLambdaFVars vs (← mkEqRefl lhs)
  let .forallE _ writes _ _ := ← inferType partialProof | throwError "missing branch footprint"
  let withWrites := mkApp partialProof (← makeRefl writes)
  let .forallE _ flags _ _ := ← inferType withWrites | throwError "missing branch flag footprint"
  return some (mkApp withWrites (← makeRefl flags))

private def framedValue (names : NameMap Name) (value : Expr) : MetaM Expr :=
  Meta.transform value (pre := fun e => do
    if e.isApp then
      if let some proof ← frameStep e then return .done proof
    if let .const n ls := e then
      if let some dest := names.find? n then return .done (.const dest ls)
    return .continue)

/-- `fuel` bounds the recursion depth, so `visit` is total by structural recursion; the caller
    passes far more than the depth of any certificate's dependencies. -/
private def visit (src dst : Name) : Nat → Name → StateT (NameMap Name) MetaM Unit
  | 0, _ => throwError "certificate replay: recursion limit"
  | fuel + 1, name => do
  if (← get).contains name then return
  let env ← getEnv
  let some idx := env.getModuleIdxFor? name | return
  unless src.isPrefixOf env.header.moduleNames[idx.toNat]! do return
  let info ← getConstInfo name
  for dep in info.type.getUsedConstants do visit src dst fuel dep
  let type := replaceNames (← get) info.type
  if type == info.type then return
  let dest := dst ++ (name.replacePrefix src .anonymous)
  let some value := info.value? true | throwError "missing certificate body {name}"
  for dep in value.getUsedConstants do visit src dst fuel dep
  let value ← framedValue (← get) value
  try
    match info with
    | .thmInfo i => addDecl (.thmDecl {i with name := dest, type, value})
    | .defnInfo i => addDecl (.defnDecl {i with name := dest, type, value})
    | _ => throwError "unexpected certificate kind {name}"
  catch ex => throwError "checking x87 frame at {name}: {ex.toMessageData}"
  modify (·.insert name dest)

/-- Recheck one generated function, retaining the original instruction table. -/
def function (src dst : Name) : CommandElabM Unit := do
  let initial : NameMap Name := ({} : NameMap Name).insert ``engineMachine ``machine
  let result ← liftTermElabM <| (visit src dst 1000000 (src ++ `funcInstrs)).run initial
  unless result.2.contains (src ++ `funcInstrs) do throwError "no certificate at {src}"

end ProvableZdr.Llama2c.Main.Startup.Status.Replay
