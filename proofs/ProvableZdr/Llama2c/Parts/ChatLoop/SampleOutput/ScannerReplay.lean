import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.ScannerImage
import Lean

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open Lean Meta Elab Command

/- Replay the existing symbolic execution proofs with the smaller entry table.
   Each changed lemma is submitted to the kernel with its specialized type.
   In particular a lookup outside the scanner table cannot be replayed. -/
private abbrev ReplayM := StateRefT (NameMap Name) MetaM

private def localPred (n : Name) : Bool :=
  let n := privateToUserName n
  [`ProvableZdr.Llama2c.Musl.Fmt, `ProvableZdr.Llama2c.ChatLoop.Decode, `ProvableZdr.Llama2c.ChatLoop.Output].any
    fun p => p.isPrefixOf n

/- Both replay functions take a recursion budget (`fuel`), so they are total by structural
   recursion. The callers pass far more than the nesting depth of any replayed proof. -/
mutual
private def replayExpr : Nat → Expr → ReplayM Expr
  | 0, _ => throwError "scanner replay: recursion limit"
  | fuel + 1, e => do
  let mut table : NameMap Name := {}
  for n in e.getUsedConstants do
    let newName ← replayConst fuel n
    if newName != n then table := table.insert n newName
  if table.isEmpty then return e
  return e.replace fun
    | .const n us => (table.find? n).map (.const · us)
    | _ => none

private def replayConst : Nat → Name → ReplayM Name
  | 0, _ => throwError "scanner replay: recursion limit"
  | fuel + 1, n => do
  if n == ``Img.image then return ``scannerImage
  if n == ``Basic.Direction.frozen then return ``direction
  if let some result := (← get).find? n then return result
  let info ← getConstInfo n
  let mut result := n
  if localPred n || (`ProvableZdr.Llama2c).isPrefixOf (privateToUserName n) then
    let ty ← replayExpr fuel info.type
    let isPred := info.isDefinition && localPred n && info.type.getForallBody.isProp
    if ty != info.type || isPred then
      let reuse ← if ty != info.type then withDefault <| isDefEq ty info.type else pure true
      if !reuse || isPred then
        let some old := info.value? true | throwError "missing scanner proof for {n}"
        let value ← replayExpr fuel old
        if !reuse || value != old then
          result := `ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Replayed ++ n
          if !(← getEnv).contains result then
            let decl := match info with
              | .thmInfo v => Declaration.thmDecl {v with name := result, type := ty, value}
              | .defnInfo v => Declaration.defnDecl {v with name := result, type := ty, value, all := [result]}
              | _ => Declaration.thmDecl {name := result, type := ty, value, levelParams := info.levelParams}
            try addDecl decl
            catch err => throwError "replaying {n}\n{err.toMessageData}"
  modify (·.insert n result)
  return result
end

elab "replay_scanner " src:ident " as " dst:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
  liftTermElabM do
    let out ← (replayConst 1000000 n).run' {}
    let i ← getConstInfo out
    addDecl (.thmDecl {
      name := (← getCurrNamespace) ++ dst.getId
      levelParams := i.levelParams
      type := i.type
      value := mkConst out (i.levelParams.map Level.param) })

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
replay_scanner Musl.Fmt.sscanf_within as scannerWithin
replay_scanner Llama2c.ChatLoop.Output.decodedFrame as decodedInside
replay_scanner Llama2c.ChatLoop.Decode.Scan.Checked.runs as runsInside

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
