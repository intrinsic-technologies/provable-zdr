/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.decfloat
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.decfloat

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] xorR32R32Effect_components movR64R64Effect_components
  pushEffect_components addR64Imm32Effect_components popR64Effect_components retEffect_components
  leaR32Effect_components addR32R32Effect_components movM32R32LowEffect storeEffect_components
  imulR32R32Imm8Effect_components imulR32R32Imm32Effect_components

theorem_by b72_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b72 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b73_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b73 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b75_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b75 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b76_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b76 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b77_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b77 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b78_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b78 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b79_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b79 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b80_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b80 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b81_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b81 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b82_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b82 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b83_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b83 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b84_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b84 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.decfloat

end ProvableZdr.Llama2c.Img
