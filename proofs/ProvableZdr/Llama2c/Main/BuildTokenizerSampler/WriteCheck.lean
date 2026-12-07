import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteRules
import Lean.Elab.Command
import Lean.Elab.Tactic

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.VM X86Proofs.Lift LinuxUser LinuxUserProofs
open Lean Elab Tactic Command

theorem tableNil : ∀ b body, (Table.nil : Table (Body KernelData)).get? b = some body →
    BodyKeeps body := by
  intro _ _ h
  cases h

theorem tableNode (v : Body KernelData) (l r : Table (Body KernelData)) (hv : BodyKeeps v)
    (hl : ∀ b body, l.get? b = some body → BodyKeeps body)
    (hr : ∀ b body, r.get? b = some body → BodyKeeps body) :
    ∀ b body, (Table.node v l r).get? b = some body → BodyKeeps body := by
  intro b body h
  cases b with
  | zero => cases h; exact hv
  | succ b =>
    simp only [Table.get?] at h
    split at h
    · exact hl _ _ h
    · exact hr _ _ h

/-- Check the decoded guard and the effect's memory components at the same address and width. -/
elab "check_file_write" : tactic => do
  let goal ← getMainTarget
  let op := goal.getAppArgs.back!
  if !op.isAppOf ``OpOn.exec then
    evalTactic (← `(tactic|
      (intro args m value k ev start files
       first | (change some (_,m) = some (value,k) at ev; cases ev; exact files)
             | (simp only [OpOn.eval] at ev; split at ev <;> cases ev; exact files)
             | contradiction)))
    return
  let args := op.getAppArgs
  let pre := args[args.size - 3]!
  let eff := args[args.size - 2]!
  let has := fun name => (pre.find? (·.isConstOf name)).isSome
  if has ``RepMovsStepPre || has ``DataMovsPre || has ``RepStosStepPre then
    let effectArgs := eff.getAppArgs
    let width ← PrettyPrinter.delab effectArgs[effectArgs.size - 3]!
    let r := mkIdent (if has ``RepStosStepPre then ``OpKeeps.repStos else if has ``RepMovsStepPre then ``OpKeeps.repMovs else ``OpKeeps.movs)
    evalTactic (← `(tactic| exact $r (n := $width)))
    return
  if has ``DataPushPre then evalTactic (← `(tactic| apply OpKeeps.push)); return
  let rule := if has ``DataLockedRmwPre then ``OpKeeps.locked
              else if has ``DataRmwPre then ``OpKeeps.rmw
              else if has ``DataAlignedStorePre then ``OpKeeps.aligned
              else if has ``DataStorePre then ``OpKeeps.store
              else ``OpKeeps.noMemory
  let name := eff.getAppFn.constName!
  let components := name.appendAfter "_components"
  let r := mkIdent rule
  evalTactic (← `(tactic| apply $r))
  if (← getEnv).contains components then
    let eqn := mkIdent components
    evalTactic (← `(tactic| intro s; first | (rw [$eqn:term]; rfl) | rfl))
  else
    let effect := mkIdent name
    evalTactic (← `(tactic| intro s; first | rfl | (simp only [$effect:term,storeEffect_components]; rfl)))

macro "check_file_body" body:ident : tactic => `(tactic|
  (unfold $body
   simp only [cutBlock,BodyKeeps,and_true]
   repeat' apply And.intro
   all_goals first | exact True.intro | check_file_write))

/-- Generate one independently checked theorem per lifted block, then combine them
in the image's binary lookup table. Both indices and table shape are kernel-checked. -/
elab "certify_file_blocks " symbol:ident count:num " as " result:ident : command => do
  let name := symbol.getId
  let path := `ProvableZdr.Llama2c.Img.Fn ++ name
  let ir := mkIdent (path ++ `ir)
  let place := mkIdent (`ProvableZdr.Llama2c.Img ++ Name.mkSimple ("place_" ++ name.toString))
  let theoremName := fun (i : Nat) => mkIdent <| result.getId.appendAfter ("_b" ++ toString i)
  for i in [:count.getNat] do
    let b := mkIdent (path ++ Name.mkSimple ("b" ++ toString i))
    let h := theoremName i
    elabCommand (← `(private theorem $h (π : Placement) : BodyKeeps ($b π) := by check_file_body $b))
  let rec tree (fuel index stride : Nat) : CommandElabM Term := do
    if index ≥ count.getNat then return ← `(tableNil)
    match fuel with
    | 0 => throwError "inconsistent block count"
    | n+1 =>
      let h := theoremName index
      let left ← tree n (index+stride) (2*stride)
      let right ← tree n (index+2*stride) (2*stride)
      `(tableNode _ _ _ ($h $place) $left $right)
  let proof ← tree (count.getNat+1) 0 1
  elabCommand (← `(theorem $result : ∀ b body, ($ir $place).blocks b = some body → BodyKeeps body :=
    $proof))

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
