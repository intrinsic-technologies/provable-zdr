/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__intscan
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__intscan

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR64Effect_components movsxdR64R32Effect_components
  addR64R64Effect_components movR64M64Effect_components movR64R64Effect_components
  cmpR64M64Effect_components movM64R64Effect_components movzxR32M8Effect_components
  cmpR32Imm8Effect_components cdqeEffect_components cmpR8Imm8Effect_components
  cmpMImm8Effect_components subMImm8Effect_components cmpR64R64Effect_components
  xorR64R64Effect_components subR64R64Effect_components movM32R32LowEffect storeEffect_components
  pushEffect_components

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

end Steps

end Fn.__intscan

end ProvableZdr.Llama2c.Img
