import Lean
import LinuxUser.Syscalls.UserMemory
import LinuxUser.Step
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # Launch-path syscall unfolding equations (lean-x86)

Provides equation-export helpers for lean-x86 syscall definitions:
- `expose_public_eqn n as a` re-exports the compiler's unfolding equation of public constant `n`
  as theorem `a` in the current namespace;
- `writeUserScalar_def` exposes the unfolding equation of the private `writeUserScalar` helper
  behind `writeUser32`/`writeUser64`.
Nothing here restates a definition. -/
namespace ProvableZdr.Gate.LinuxLemmas
open Lean Elab Command Term Meta

/-- `expose_public_eqn n as a` adds the public theorem `a`, the unfolding equation of `n`. -/
syntax (name := exposePublicEqn) "expose_public_eqn " ident " as " ident : command

@[command_elab exposePublicEqn] def elabExposePublicEqn : CommandElab := fun stx => do
  match stx with
  | `(expose_public_eqn $n:ident as $a:ident) =>
    liftTermElabM do
      let c ← realizeGlobalConstNoOverloadWithInfo n
      let some eq ← getUnfoldEqnFor? c (nonRec := true) | throwError "no unfolding equation for {c}"
      let info ← getConstInfo eq
      let name := (← getCurrNamespace) ++ a.getId
      addDecl <| Declaration.thmDecl {
        name, levelParams := info.levelParams, type := info.type,
        value := mkConst eq (info.levelParams.map mkLevelParam) }
  | _ => throwUnsupportedSyntax

expose_eqn LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar as writeUserScalar_def

/-- `Engine.completeSyscall` now splits a returned restart code into two gaps (the clone-restart
environment gap and `restartCodeGap`); neither continues the run. -/
theorem gap_ite_ne_next {c : Prop} [Decidable c] {a b : LinuxUser.Gap} {u : LinuxUser.KernelState}
    {es : List LinuxUser.Event} :
    (if c then LinuxUser.Step.Result.gap a else LinuxUser.Step.Result.gap b) ≠
      LinuxUser.Step.Result.next u es := by
  by_cases h : c <;> simp [h]

end ProvableZdr.Gate.LinuxLemmas
