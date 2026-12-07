/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Not
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components testR32R32Effect_components
  cmpMImm8Effect_components movR64M64Effect_components cmpR32Imm8Effect_components
  movR32R32Effect_components addR32Imm8Effect_components addR64M64Effect_components
  movM32R32LowEffect storeEffect_components notR32Effect_components shrR32Effect_components
  addR64Imm8Effect_components shlR64Effect_components

theorem_by b61_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b61 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b62_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b62 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b63_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b63 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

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

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
