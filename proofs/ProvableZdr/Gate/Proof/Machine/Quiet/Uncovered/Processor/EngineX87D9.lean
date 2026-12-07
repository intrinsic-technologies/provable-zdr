import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineX87Arms

/-! D9 contains the x87 environment, transcendental and stack selectors.
Check its direct instruction callees before the dispatcher. -/

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

#keeps_ctl X86.Instructions.F2XM1
#keeps_ctl X86.Instructions.FSIN
#keeps_ctl X86.Instructions.FCOS
#keeps_ctl X86.Instructions.FPTAN
#keeps_ctl X86.Instructions.FSINCOS
#keeps_ctl X86.Instructions.FPATAN
#keeps_ctl X86.Helpers.Emulate_FYL2X

-- Branch conditions use only operand bits. The frame holds on either side, so
-- leave each condition abstract instead of reducing the floating-point comparison.
local syntax "walk_log_branch" : tactic
open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| walk_log_branch) => withMainContext do
    let computation := (← getMainTarget).consumeMData.appArg!.headBeta
    if computation.isAppOf ``ite then
      evalTactic (← `(tactic| apply pkeeps_ite <;> intro <;> walk_log_branch))
    else if computation.isAppOf ``Bind.bind then
      evalTactic (← `(tactic| refine pkeeps_bind _ _ ?_ (fun _ => ?_) <;> walk_log_branch))
    else
      evalTactic (← `(tactic| keeps_ctl))

/-- Classifying either operand only reads its value. Split on both classes before
walking the logarithm, so each proof sees a single arithmetic branch. -/
theorem Thm.X86.Helpers.FP87.Log2_Multiply {σ : Type}
    [_root_.X86.Helpers.Emulate_FYL2X.Binding σ] (x y : _root_.X86.Helpers.F80_Type) :
    PKeeps (_root_.X86.Helpers.FP87.Log2_Multiply (σ := σ) x y) := by
  unfold _root_.X86.Helpers.FP87.Log2_Multiply
  refine pkeeps_bind _ _ (by keeps_ctl) fun flags => ?_
  refine pkeeps_bind _ _ (by keeps_ctl) fun xClass => ?_
  refine pkeeps_bind _ _ (by keeps_ctl) fun yClass => ?_
  cases xClass <;> cases yClass <;> dsimp only <;> (as_aux_lemma => walk_log_branch)

#keeps_ctl X86.Instructions.Operations.FYL2X
#keeps_ctl X86.Instructions.FYL2X
#keeps_ctl X86.Instructions.FYL2XP1
#keeps_ctl X86.Instructions.FNSTENV_MEMmem14_2
#keeps_ctl X86.Instructions.FNSTENV_MEMmem28_2
#keeps_ctl X86.Instructions.FNSTENV_MEMmem28_3
#keeps_ctl X86.Instructions.FST_MEMmem32real_ST0
#keeps_ctl X86.Instructions.FSTP_MEMmem32real_ST0
#keeps_ctl X86.Instructions.FSTPNCE_X87_ST0
#keeps_ctl X86.Instructions.FLD_ST0_MEMmem32real
#keeps_ctl X86.Instructions.FLD_ST0_X87
#keeps_ctl X86.Instructions.FLD1
#keeps_ctl X86.Instructions.FLDL2T
#keeps_ctl X86.Instructions.FLDL2E
#keeps_ctl X86.Instructions.FLDPI
#keeps_ctl X86.Instructions.FLDLG2
#keeps_ctl X86.Instructions.FLDLN2
#keeps_ctl X86.Instructions.FLDZ
#keeps_ctl X86.Instructions.FLDCW_MEMmem16
#keeps_ctl X86.Instructions.FNSTCW_MEMmem16
#keeps_ctl X86.Instructions.FCHS
#keeps_ctl X86.Instructions.FXCH_ST0_X87
#keeps_ctl X86.Instructions.FABS
#keeps_ctl X86.Instructions.FDECSTP
#keeps_ctl X86.Instructions.FINCSTP
#keeps_ctl X86.Instructions.FNOP
#keeps_ctl X86.Instructions.FTST
#keeps_ctl X86.Instructions.FXAM
#keeps_ctl X86.Instructions.FRNDINT
#keeps_ctl X86.Instructions.FSCALE
#keeps_ctl X86.Instructions.FXTRACT
#keeps_ctl X86.Instructions.FLDENV_MEMmem14_2
#keeps_ctl X86.Instructions.FLDENV_MEMmem28_2
#keeps_ctl X86.Instructions.FLDENV_MEMmem28_3
#keeps_ctl X86.Instructions.FSQRT
#keeps_ctl X86.Instructions.FPREM
#keeps_ctl X86.Instructions.FPREM1

set_option maxRecDepth 100000 in
#keeps_ctl X86.Helpers.Decode_Legacy_0_Opcode_D9

end ProvableZdr.Gate.Proof.Census.KeepsCtl
