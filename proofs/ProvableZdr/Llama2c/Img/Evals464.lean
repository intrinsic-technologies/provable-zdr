/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Jmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32Imm32Effect_components xorR32R32Effect_components
  movR64Imm32Effect_components movR64R64Effect_components pushEffect_components
  movR64M64Effect_components subR64M64Effect_components addR64M64Effect_components
  cmpMImm8Effect_components movR32M32LowEffect_components addR32Imm8Effect_components
  cmpR32Imm8Effect_components leaR64Effect_components movsxdR64M32Effect_components
  addR64R64Effect_components jmpR64Effect_components testR32R32Effect_components
  orR32Imm8Effect_components

theorem_by b275_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b275 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b276_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b276 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b277_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b277 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b278_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b278 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b279_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b279 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b280_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b280 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b281_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b281 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b282_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b282 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b283_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b283 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b284_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b284 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b285_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b285 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
