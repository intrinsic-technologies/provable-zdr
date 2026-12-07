/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR32Effect_components movzxR32M8Effect_components
  movR64R64Effect_components movR32R32Effect_components leaR64Effect_components
  cmpR32Imm8Effect_components movM32Imm32Effect storeEffect_components cmpAlImm8Effect_components
  movR32Imm32Effect_components shlR64ClEffect_components testR32Imm32Effect_components
  testR32R32Effect_components cmovR32R32Effect_components

theorem_by b64_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b64 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b65_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b65 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b66_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b66 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b67_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b67 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b68_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b68 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b69_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b69 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b70_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b70 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b71_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b71 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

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

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
