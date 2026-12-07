import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Llama2c.Img.Link
import Lean.Elab.Command

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative
open Lean Elab Command
open X86.UserProcess X86Proofs.VM LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng.ScratchDepth.Interior

/-- The stdio dispatch blocks add an indirect, memory-operand CALL to the
    instruction forms already handled by the allocator checker. -/
macro "checkpoint_block_local" body:ident : tactic => `(tactic|
  (unfold $body
   repeat' (apply expiryLocal_cons
            · intro args k file timer deadline time
              first
              | check_expiry_op
              | (apply exec_local
                 · intro s pc
                   apply and_congr
                   · simp (disch := exact pc) only [forAllInputs_dataCallMemPre,forAllInputs_dataCallPre]
                     all_goals rfl
                   · rfl
                 · intro s; rfl))
   trivial))

/-- Assemble the locality proofs in the same order as the generated block table.
    At depth d, its two child indices are i + 2^d and i + 2^(d+1). -/
private def localTree (lemmas : Array Ident) : Nat → Nat → Nat → CommandElabM (TSyntax `term)
  | 0, _, _ => `(expiryLocal_table_nil _)
  | fuel + 1, i, stride => do
    let some leaf := lemmas[i]? | return ← `(expiryLocal_table_nil _)
    let left ← localTree lemmas fuel (i + stride) (stride * 2)
    let right ← localTree lemmas fuel (i + 2 * stride) (stride * 2)
    `(expiryLocal_table_node _ _ _ _ ($leaf _ _) $left $right)

/-- Check every block against the expiry rules and link the individual proofs
    to the concrete function's block lookup. -/
elab "checkpoint_locality " fn:ident size:num : command => do
  let sym := fn.getId
  let ir := mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ sym ++ `ir)
  let place := mkIdent (`ProvableZdr.Llama2c.Img ++ Name.mkSimple ("place_" ++ sym.toString))
  let mut lemmas := #[]
  for i in [:size.getNat] do
    let block := Name.mkSimple ("b" ++ toString i)
    let body := mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ sym ++ block)
    let leaf := mkIdent (sym ++ block)
    elabCommand (← `(command| private theorem $leaf (cm : CodeMap) (p : Placement) :
        ExpiryLocal cm ($body p) := by checkpoint_block_local $body))
    lemmas := lemmas.push leaf
  let tree ← localTree lemmas lemmas.size 0 1
  let name := mkIdent (sym ++ `blocks)
  elabCommand (← `(command| theorem $name : ∀ b body, ($ir $place).blocks b = some body →
      ExpiryLocal code body := $tree))

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative
