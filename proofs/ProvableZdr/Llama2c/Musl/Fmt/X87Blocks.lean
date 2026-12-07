import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Cvtsi2sd
import X86Proofs.Lift.Generated.Values.Mulsd
import X86Proofs.Lift.Generated.Values.Movsd
import ProvableZdr.Llama2c.Musl.Fmt.X87Eval
import ProvableZdr.Llama2c.Img.Fn.decfloat
import ProvableZdr.Llama2c.Img.Fn.strtod

/-! Step equations for the two lifted blocks with binary64 x87 transfers that the
generator leaves without one: decfloat block 74 (`fldl` at 0x40d09d) and strtod
block 1 (`fstpl` at 0x40c134). They use the same `cfg_eval` evaluation as the
generated shards, with `Fmt.X87Eval`'s outputs and guards. -/

namespace ProvableZdr.Llama2c.Img
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs
open ProvableZdr.Llama2c.Musl.Fmt

attribute [local cfg_eval] pxorXmmXmmEffect_components cvtsi2sdXmmM32Effect_components
  mulsdXmmXmmEffect_components movsdM64XmmEffect_components movsdXmmM64Effect_components
  addR64Imm8Effect_components retEffect_components
  fld64Effect_fpr0 fld64Effect_fpr1 fld64Effect_fpr2 fld64Effect_fpr3
  fld64Effect_fpr4 fld64Effect_fpr5 fld64Effect_fpr6 fld64Effect_fpr7 fld64Effect_ftw fld64Effect_fsw
  fstp64Effect_ftw fstp64Effect_fsw fstp64Effect_external
  x87Top_reg read_fsw_reg read_ftw_reg read_fcw_reg read_fpr_reg fld64Value_mem
  Reg.read_write_fsw_kernel Reg.read_write_ftw_kernel Reg.read_write_fcw_kernel Reg.read_write_fpr_kernel

namespace Fn.decfloat
variable (cm : CodeMap) (mem : LinuxUser.KernelData)

theorem_by b74_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b74 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores
  rfl

end Fn.decfloat

namespace Fn.strtod
variable (cm : CodeMap) (mem : LinuxUser.KernelData)

theorem_by b1_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b1 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores
  rfl

end Fn.strtod
end ProvableZdr.Llama2c.Img
