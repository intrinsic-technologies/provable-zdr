/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__cosdf
import ProvableZdr.Llama2c.Img.Fn.__lctrans
import ProvableZdr.Llama2c.Img.Fn.__lctrans_impl
import ProvableZdr.Llama2c.Img.Fn.__vdsosym
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addsd
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movapd
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Mulsd
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__vdsosym

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] cmpMImm8Effect_components movR32M32Effect_components
  movR64R64Effect_components movM64R64Effect_components addR64R64Effect_components
  pushEffect_components movR64M64Effect_components movR32Imm32Effect_components
  testR32R32Effect_components testR64R64Effect_components movzxR32M16Effect_components

theorem_by b54_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b54 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b55_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b55 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b56_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b56 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b57_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b57 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b58_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b58 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__vdsosym

namespace Fn.__lctrans_impl

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64R64Effect_components retEffect_components

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__lctrans_impl

namespace Fn.__lctrans

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__lctrans

namespace Fn.__cosdf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] mulsdXmmXmmEffect_components movsdXmmM64Effect_components
  movapdXmmXmmEffect_components addsdXmmM64Effect_components addsdXmmXmmEffect_components

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mulsFlags, mulsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

end Steps

end Fn.__cosdf

end ProvableZdr.Llama2c.Img
