import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import LinuxUserProofs.Lift.X87
import ProvableZdr.Llama2c.Img.Link
import Lean.Elab.Command

/-! Timer-expiry locality tactic and command macro for the `chat` closure.

    Extends `CheckpointNative.checkpoint_locality` to cover all `.exec` guard
    shapes occurring in the `chat` closure: indirect jumps (`DataJmpRegPre`),
    indirect calls (`DataCallPre`, `DataCallMemPre`, `DataCallMemRexPre`),
    division (`DivPre`), memory pushes (`DataPushMemPre`), and masked SSE
    operations (`FpMasked`).
-/

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Local

open Lean Elab Command
open X86.UserProcess X86Proofs.Lift X86Proofs.VM LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng.ScratchDepth.Interior

/-- Any unlifted `cutBlock` is trivially expiry-local since `.cut` always evaluates to `none`. -/
theorem expiryLocal_cutBlock (cm : CodeMap) {n : Nat} (p : BitVec 64) :
    ExpiryLocal cm (cutBlock (Label := Target) (sig := Target.sig) (n := n) p) := by
  unfold cutBlock
  apply expiryLocal_cons
  · intro args k file timer deadline time
    simp [OpOn.eval]
  · trivial

macro "chat_block_local" body:ident : tactic => `(tactic|
  (unfold $body
   repeat' (apply expiryLocal_cons
            · intro args k file timer deadline time
              first
              | check_expiry_op
              | (apply exec_local
                 · intro s pc
                   apply and_congr
                   · simp (disch := exact pc) only [
                       X87Guard, FpMasked, DivPre,
                       forAllInputs_dataCallMemPre, forAllInputs_dataCallMemRexPre,
                       forAllInputs_dataCallPre, forAllInputs_dataJmpRegPre,
                       forAllInputs_dataPushMemPre, forAllInputs_divPre,
                       forAllInputs_dataLoadPre, forAllInputs_dataStorePre,
                       forAllInputs_dataAlignedLoadPre, forAllInputs_dataAlignedStorePre,
                       forAllInputs_dataRetPre, forAllInputs_dataRmwPre,
                       forAllInputs_dataLockedRmwPre, forAllInputs_dataMovsPre,
                       forAllInputs_repStosStepPre, forAllInputs_repMovsStepPre,
                       forAllInputs_rip]
                     all_goals rfl
                   · rfl
                 · intro s; rfl))
   first | trivial | exact expiryLocal_cutBlock _ _))

private def localTree (lemmas : Array Ident) : Nat → Nat → Nat → CommandElabM (TSyntax `term)
  | 0, _, _ => `(expiryLocal_table_nil _)
  | fuel + 1, i, stride => do
    let some leaf := lemmas[i]? | return ← `(expiryLocal_table_nil _)
    let left ← localTree lemmas fuel (i + stride) (stride * 2)
    let right ← localTree lemmas fuel (i + 2 * stride) (stride * 2)
    `(expiryLocal_table_node _ _ _ _ ($leaf _ _) $left $right)

/-- Check every block of `fn` against timer-expiry locality and assemble the
    binary block-table theorem `blocks`. -/
elab "chat_locality " fn:ident size:num : command => do
  let sym := fn.getId
  let ir := mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ sym ++ `ir)
  let place := mkIdent (`ProvableZdr.Llama2c.Img ++ Name.mkSimple ("place_" ++ sym.toString))
  let mut lemmas := #[]
  for i in [:size.getNat] do
    let block := Name.mkSimple ("b" ++ toString i)
    let body := mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ sym ++ block)
    let leaf := mkIdent (Name.mkSimple ("loc_" ++ toString i))
    elabCommand (← `(command| private theorem $leaf (cm : CodeMap) (p : Placement) :
        ExpiryLocal cm ($body p) := by chat_block_local $body))
    lemmas := lemmas.push leaf
  let tree ← localTree lemmas lemmas.size 0 1
  let blocksName := mkIdent `blocks
  elabCommand (← `(command| theorem $blocksName : ∀ b body, ($ir $place).blocks b = some body →
      ExpiryLocal code body := $tree))

end ProvableZdr.Llama2c.Certificates.ChatCode.Local
