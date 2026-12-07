import Lean

/-! The registry proofs name the `fn` and `ir` constants of a relocatable object.
For a re-lifted entry, replay only declarations whose types or definitions depend
on those constants. The kernel checks the new terms with ordinary `addDecl`.
The public instances state the original musl contracts explicitly.

A fixed-placement replay also specializes the registry's placement binders.
The registry may name data relocations that the linked executable has folded
into immediates. In that case its placement supplies those symbols while each
image entry and IR application uses the image's own placement. -/

namespace ProvableZdr.Llama2c.Registry.Replay

open Lean Elab Command

structure PlacementNames where
  image : Name
  registry : Name

private def renameConstants (names : NameMap Name) (expr : Expr) : Expr :=
  expr.replace fun
    | .const n levels => (names.find? n).bind fun dest =>
      if n == dest then none else some (.const dest levels)
    | _ => none

private def specialize (p : PlacementNames) (entries : List Name) : Nat → Expr → Expr
  | 0, e => e
  | fuel + 1, e =>
    let registry := mkConst p.registry
    let image := mkConst p.image
    let specializeBody (body : Expr) := (body.instantiate1 registry).liftLooseBVars 0 1
    let changed := e.replace fun
      | .forallE n d b bi =>
        if d.isConstOf `X86Proofs.VM.Placement && b.hasLooseBVar 0 then
          some (.forallE n d (specializeBody b) bi)
        else none
      | .lam n d b bi =>
        if d.isConstOf `X86Proofs.VM.Placement && b.hasLooseBVar 0 then
          some (.lam n d (specializeBody b) bi)
        else none
      | .proj `X86Proofs.VM.Entry 1 entry =>
        if p.image != p.registry && entry.isAppOfArity `X86Proofs.VM.Entry.mk 3 then some registry
        else none
      | .app f x =>
        if p.image == p.registry then none
        else if f.isAppOfArity `X86Proofs.VM.Entry.place 1 && x.isAppOfArity `X86Proofs.VM.Entry.mk 3 then
          some registry
        else
          let imageIR := entries.any fun n => f.isConstOf (n ++ `ir)
          let imageEntry := f.isAppOfArity `X86Proofs.VM.Entry.mk 2 &&
            entries.any fun n => f.appArg!.isConstOf (n ++ `fn)
          if (imageIR || imageEntry) && x != image then some (.app f image) else none
      | _ => none
    if changed == e then e else specialize p entries fuel changed

private def replayDeps (moduleRoot dest root : Name) (atPlacement : Expr → Expr) :
    Nat → Name → StateT (NameMap Name) CoreM Name
  | 0, name => throwError "registry dependency depth exceeded at {name}"
  | fuel + 1, name => do
    if let some mapped := (← get).find? name then return mapped
    let env ← getEnv
    let some idx := env.getModuleIdxFor? name | return name
    unless moduleRoot.isPrefixOf env.header.moduleNames[idx.toNat]! do return name
    let decl ← getConstInfo name
    let visit := replayDeps moduleRoot dest root atPlacement fuel
    for dep in decl.type.getUsedConstants do discard <| visit dep
    let type := renameConstants (← get) decl.type
    let newName := if name == root then dest else dest ++ name
    match decl with
    | .defnInfo info =>
      for dep in info.value.getUsedConstants do discard <| visit dep
      let value := renameConstants (← get) info.value
      if type != info.type || value != info.value then
        addDecl (.defnDecl {info with name := newName, type := atPlacement type, value := atPlacement value})
        modify fun m => m.insert name newName
        return newName
    | .thmInfo info =>
      if type != info.type then
        for dep in info.value.getUsedConstants do discard <| visit dep
        let value := renameConstants (← get) info.value
        addDecl (.thmDecl {info with name := newName, type := atPlacement type, value := atPlacement value})
        modify fun m => m.insert name newName
        return newName
    | _ =>
      if type != decl.type then throwError "cannot replay registry declaration {name}"
    modify fun m => m.insert name name
    return name

/-- Replay the proof and its dependencies in one module namespace, replacing
    the named constants. Every generated declaration is checked by the kernel. -/
def substitute (src dest moduleRoot : Name) (names : NameMap Name)
    (fix : Expr → Expr := id) : CommandElabM Unit := do
  let name ← liftCoreM <| (replayDeps moduleRoot dest src fix 512 src).run' names
  unless name == dest do throwError "no substituted constant in {src}"

/-- Recheck a named upstream proof after substituting the indicated generated entry namespaces. -/
def contract (src dest : Name) (entries : List (Name × Name))
    (placement : Option PlacementNames := none) (fields : List Name := [`fn, `ir]) : CommandElabM Unit := do
  let mut names : NameMap Name := {}
  for (old, new) in entries do
    for field in fields do names := names.insert (old ++ field) (new ++ field)
  let fix := placement.elim id fun p => specialize p (entries.map Prod.snd) 32
  substitute src dest `LinuxUserProofs.Musl names fix

end ProvableZdr.Llama2c.Registry.Replay
