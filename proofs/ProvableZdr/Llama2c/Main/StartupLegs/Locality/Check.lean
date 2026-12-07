import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Llama2c.Img.Image
import ProvableZdr.Llama2c.Main.JumpTable

namespace ProvableZdr.Llama2c.Composition.Startup.Locality
open X86Proofs.VM LinuxUser LinuxUserProofs.VM Llama2c.Img
open Lean Elab Command
open X86Proofs X86Proofs.Lift LinuxUserProofs Mallocng.ScratchDepth.Interior

/-- The CRT uses indirect calls; the parser also uses x87 and integer division. -/
macro "startup_guard" : tactic => `(tactic|
  (intro s pc
   first | rfl | (apply and_congr
                  · simp (config := { failIfUnchanged := false }) (disch := exact pc) only
                      [X87Guard, FpMasked, ProvableZdr.Llama2c.Main.jumpInputs, forAllInputs_dataLoadPre, forAllInputs_dataStorePre,
                       forAllInputs_dataRetPre, forAllInputs_dataRmwPre, forAllInputs_dataLockedRmwPre,
                       forAllInputs_dataAlignedLoadPre, forAllInputs_dataAlignedStorePre,
                       forAllInputs_dataMovsPre, forAllInputs_repStosStepPre, forAllInputs_repMovsStepPre,
                       forAllInputs_dataCallPre, forAllInputs_dataCallMemPre, forAllInputs_dataCallMemRexPre,
                       forAllInputs_dataPushMemPre, forAllInputs_dataJmpRegPre, forAllInputs_divPre,
                       forAllInputs_rip]
                    all_goals rfl
                  · rfl)))

elab "startup_op" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainTarget
  let some (_, lhs, _) := goal.eq? | throwError "expected an operation equality"
  if lhs.getAppArgs.any (·.isAppOf ``OpOn.exec) then
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      (apply exec_local
       · startup_guard
       · intro s; rfl)))
  else
    Lean.Elab.Tactic.evalTactic (← `(tactic| check_expiry_op))

macro "startup_instructions" body:ident : tactic => `(tactic|
  (unfold $body
   repeat' (apply expiryLocal_cons
            · intro args k file timer deadline time
              startup_op)
   trivial))

/-- Prove the timer commutation law separately for each lifted block and
    reconstruct the lookup table for precisely the named startup function. -/
elab "startup_local " symbol:ident " as " result:ident : command => do
  let sym := symbol.getId
  let path := `ProvableZdr.Llama2c.Img.Fn ++ sym
  let ir := mkIdent (path ++ `ir)
  let place := mkIdent (`ProvableZdr.Llama2c.Img ++ Name.mkSimple ("place_" ++ sym.toString))
  let bodyName := fun (i : Nat) => path ++ Name.mkSimple ("b" ++ toString i)
  let fact := fun (i : Nat) => mkIdent (result.getId.appendAfter ("_b" ++ toString i))
  let env ← getEnv
  let mut count := 0
  while env.contains (bodyName count) do
    let b := mkIdent (bodyName count)
    let h := fact count
    elabCommand (← `(private theorem $h (π : Placement) : ExpiryLocal code ($b π) := by
      startup_instructions $b))
    count := count + 1
  if count == 0 then throwError "no registered blocks for {sym}"
  let rec table (fuel idx stride : Nat) : CommandElabM Term := do
    if idx ≥ count then return ← `(expiryLocal_table_nil _)
    match fuel with
    | 0 => throwError "inconsistent block table for {sym}"
    | n+1 =>
      let left ← table n (idx+stride) (2*stride)
      let right ← table n (idx+2*stride) (2*stride)
      let block := fact idx
      `(expiryLocal_table_node _ _ _ _ ($block $place) $left $right)
  let proof ← table (count+1) 0 1
  elabCommand (← `(theorem $result : ∀ b body, ($ir $place).blocks b = some body →
    ExpiryLocal code body := $proof))

end ProvableZdr.Llama2c.Composition.Startup.Locality
