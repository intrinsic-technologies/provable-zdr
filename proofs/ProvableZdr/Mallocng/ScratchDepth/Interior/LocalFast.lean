import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalEffect
import Lean.Elab.Tactic

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUserProofs LinuxUserProofs.VM
open Lean Elab Tactic

/-- Select the commutation rule by the syntactic lifted operation, avoiding
    reduction of an unrelated instruction definition during proof search. -/
elab "check_expiry_op" : tactic => do
  let goal ← getMainTarget
  let some (_, lhs, _) := goal.eq? | throwError "expected an operation equality"
  let args := lhs.getAppArgs
  if args.any (·.isAppOf ``OpOn.out) then
    evalTactic (← `(tactic| apply out_local; intro s; rfl))
  else if args.any (·.isAppOf ``OpOn.exec) then
    evalTactic (← `(tactic|
      (apply exec_local
       · expiry_guard
       · intro s; rfl)))
  else
    evalTactic (← `(tactic| first | rfl | (simp only [OpOn.eval]; split <;> rfl)))

macro "local_instructions" body:ident : tactic => `(tactic|
  (unfold $body
   repeat' (apply expiryLocal_cons
            · intro args k file timer deadline time
              check_expiry_op)
   trivial))

end ProvableZdr.Mallocng.ScratchDepth.Interior
