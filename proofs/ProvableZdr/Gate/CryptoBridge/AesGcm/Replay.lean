import Lean.Elab.Command
import Lean.Util.ReplaceExpr
import ProvableZdr.Gate.CryptoBridge.AesGcm.BlockProof
import ProvableZdr.Gate.CryptoBridge.AesGcm.Body.Branches

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open Lean Elab Command

private def blockName (n : Name) : Option Name :=
  match n with
  | .str parent name =>
    if parent == `AesGcm.Proofs.Machine.LIR && name.startsWith "rest_" then
      some (.str `ProvableZdr.Gate.CryptoBridge.AesGcm.TraceBlocks name)
    else none
  | _ => none

private def replayName (n : Name) : Option Name :=
  if Name.isPrefixOf `AesGcm.CFG.Lift.RestInside n then
    some (n.replacePrefix `AesGcm.CFG.Lift.RestInside `ProvableZdr.Gate.CryptoBridge.AesGcm.CursorInside)
  else if Name.isPrefixOf `AesGcm.CFG.Lift.Rest n then
    some (n.replacePrefix `AesGcm.CFG.Lift.Rest `ProvableZdr.Gate.CryptoBridge.AesGcm.CursorRest)
  else blockName n

/-- The primitive spells the jump address as a BitVec numeral. Its second
OfNat argument selects the checked decoder theorem for the same address. -/
private def replayBranch (e : Expr) : Option Expr := do
  let .const n levels := e.getAppFn | none
  guard ((n == `AesGcm.CFG.Lift.Rest.jmp && e.getAppNumArgs == 16) ||
         (n == `AesGcm.CFG.Lift.Rest.jcc && e.getAppNumArgs == 22))
  let args := e.getAppArgs
  let addr ← args[6]?
  guard (addr.isAppOfArity `OfNat.ofNat 3)
  let lit ← addr.getAppArgs[1]?
  let pc ← lit.rawNatLit?
  let dest ← replayName n
  let checked := Name.str `ProvableZdr.Gate.CryptoBridge.AesGcm.Branches s!"at_{pc}"
  return mkApp (mkAppN (.const dest levels) args) (.const checked [])

private def replayExpr (expr : Expr) : Expr :=
  expr.replace fun e =>
    match e with
    | .const n levels => (replayName n).map (.const · levels)
    | .app .. => replayBranch e
    | _ => none

/-- Replay a primitive block proof through the constructors that retain its
instruction witnesses. Lean checks the resulting declaration against the
translated statement, including every operand index and remap. -/
elab "aes_replay " src:ident : command => do
  let name ← liftCoreM (realizeGlobalConstNoOverloadWithInfo src)
  let some dest := blockName name | throwErrorAt src "expected a lifted AES block theorem"
  let .thmInfo old ← getConstInfo name | throwErrorAt src "expected a theorem"
  liftCoreM <| addDecl (.thmDecl {
    name := dest
    levelParams := old.levelParams
    type := replayExpr old.type
    value := replayExpr old.value })

end ProvableZdr.Gate.CryptoBridge.AesGcm
