import Hkdf.Proofs.Common.Instructions.Imul.Spec
import X86Proofs.Instructions.Imul.Generated.RR.Triple
import X86Proofs.Core.Gpr
import X86Proofs.Step.Decode
import X86Proofs.Step.Prefix

set_option autoImplicit false

open X86Proofs

namespace Hkdf.Proofs.Common.Instructions

open X86 X86.Machine X86.UserProcess

theorem imul_r64_r64_effect_step [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
    StepEffect (fun s => s.RIP = p) (codeRange p [rex, 0x0F, 0xAF, modrm])
      (imulR64R64Effect p (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
        (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) := by
  have same (s : RamState) (dst src : BitVec 5) :
      X86Proofs.imulR64R64Effect p 4 dst src s = imulR64R64Effect p dst src s := by
    simp [X86Proofs.imulR64R64Effect, imulR64R64Effect, X86Proofs.imulFlags,
      imulFlags64, imulOverflow64, X86Proofs.ofInt_toInt_mul, bne, Bool.beq_eq_decide_eq]
  simpa only [StepEffect, same] using
    (X86Proofs.imul_r64_r64_effect_step (σ := Ram) p rex hrex modrm hmod)

end Hkdf.Proofs.Common.Instructions
