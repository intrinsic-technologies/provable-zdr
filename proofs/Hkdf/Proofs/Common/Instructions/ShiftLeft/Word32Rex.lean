import Hkdf.Proofs.Common.Instructions.ShiftLeft.Word32

set_option autoImplicit false

namespace Hkdf.Proofs.Common.Instructions.ShiftLeft

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

theorem shl_r32_imm8_rex_effect_step [Bindings] (p : BitVec 64) (rex modrm imm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 4) :
    StepEffect (fun s => s.RIP = p) (codeRange p [rex, 0xC1, modrm, imm])
      (shlR32Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (shiftCount 32 imm.toBitVec)) := by
  simpa only [StepEffect, X86Proofs.shlR32Effect, shlR32Effect, target_shlFlags] using
    (X86Proofs.shl_r32_imm8_rex_effect_step (σ := Ram) p rex modrm imm hrex hmod hreg)

end Hkdf.Proofs.Common.Instructions.ShiftLeft
