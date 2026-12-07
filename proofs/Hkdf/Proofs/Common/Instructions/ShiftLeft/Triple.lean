import Hkdf.Proofs.Common.Instructions.ShiftLeft.Spec
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Core.Gpr
import X86Proofs.Step.Decode
import X86Proofs.Step.Prefix
import X86Proofs.Program.Effect
import X86Proofs.Step.FetchImm

namespace Hkdf.Proofs.Common.Instructions.ShiftLeft

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

def shlR64Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (s : RamState) : Effect :=
  let a := (Operand.reg dst : Operand 64).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64), a <<< c⟩]
    flags := some (shlFlags (StatusFlags.ofRFLAGS s.RFLAGS) c a) }

theorem shlR64Effect_components (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat)
    (s : RamState) : (shlR64Effect p len dst c s).components = [.reg dst, .flags, .rip] := rfl

theorem shl_r64_imm8_effect_step [Bindings] (p : BitVec 64) (rex modrm imm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 4) :
    StepEffect (fun s => s.RIP = p) (codeRange p [rex, 0xC1, modrm, imm])
      (shlR64Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (shiftCount 64 imm.toBitVec)) := by
  simpa only [StepEffect, X86Proofs.shlR64Effect, shlR64Effect, target_shlFlags] using
    (X86Proofs.shl_r64_imm8_effect_step (σ := Ram) p rex modrm imm hrex hmod hreg)

end Hkdf.Proofs.Common.Instructions.ShiftLeft
