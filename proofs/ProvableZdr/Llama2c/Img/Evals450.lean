/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Jmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components addR32Imm8Effect_components
  cmpR32Imm8Effect_components leaR64Effect_components movsxdR64M32Effect_components
  addR64R64Effect_components jmpR64Effect_components movR64M64Effect_components movM8R8Effect
  storeEffect_components movM16R16Effect movR64R64Effect_components pushEffect_components
  testR32R32Effect_components andR32Imm8Effect_components movR32Imm32Effect_components

theorem_by b136_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b136 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b137_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b137 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b138_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b138 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b139_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b139 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b140_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b140 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b141_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b141 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b142_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b142 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b143_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b143 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b144_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b144 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b145_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b145 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b146_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b146 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
