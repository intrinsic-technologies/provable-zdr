import Lean

/-! Access to the frozen statement's `private` helpers.

The monitor and session in `ProvableZdr.Spec.Gate` are written with module-private helpers. This
toolchain has no `open private`, so these commands name the constants by their private name and
re-export their unfolding equations as public theorems with identical statements. Nothing here
changes or restates a definition: each alias is the compiler's own equation lemma. -/
namespace ProvableZdr.Gate.Contracts.Attempt
open Lean Elab Command Term Meta

/-- `privconst% M n` is the private constant `n` declared in module `M`. -/
syntax (name := privconst) "privconst% " ident ident : term

@[term_elab privconst] def elabPrivconst : TermElab := fun stx _ => do
  match stx with
  | `(privconst% $m:ident $n:ident) =>
    let c := mkPrivateNameCore m.getId.eraseMacroScopes n.getId.eraseMacroScopes
    unless (← getEnv).contains c do throwError "unknown private constant {c}"
    mkConstWithLevelParams c
  | _ => throwUnsupportedSyntax

/-- `expose_eqn M n as a` adds the public theorem `a`, the unfolding equation of private `n` in `M`. -/
syntax (name := exposeEqn) "expose_eqn " ident ident " as " ident : command

@[command_elab exposeEqn] def elabExposeEqn : CommandElab := fun stx => do
  match stx with
  | `(expose_eqn $m:ident $n:ident as $a:ident) =>
    let c := mkPrivateNameCore m.getId.eraseMacroScopes n.getId.eraseMacroScopes
    liftTermElabM do
      unless (← getEnv).contains c do throwError "unknown private constant {c}"
      let some eq ← getUnfoldEqnFor? c (nonRec := true) | throwError "no unfolding equation for {c}"
      let info ← getConstInfo eq
      let name := (← getCurrNamespace) ++ a.getId
      addDecl <| Declaration.thmDecl {
        name, levelParams := info.levelParams, type := info.type,
        value := mkConst eq (info.levelParams.map mkLevelParam) }
  | _ => throwUnsupportedSyntax

end ProvableZdr.Gate.Contracts.Attempt
