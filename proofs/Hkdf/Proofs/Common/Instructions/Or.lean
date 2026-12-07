import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Program.Compose

set_option autoImplicit false

namespace Hkdf.Proofs.Common.Instructions.Or

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

def orFlags {n : Nat} (r : BitVec n) : StatusFlagsOutcome where
  CF := some false
  PF := some (evenParity (r.extractLsb' 0 8))
  AF := none
  ZF := some (r == 0)
  SF := some r.msb
  OF := some false

def orR64R64Effect (p : BitVec 64) (dst src : BitVec 5) (s : RamState) : Effect :=
  let r := (Operand.reg dst : Operand 64).read s ||| (Operand.reg src : Operand 64).read s
  { rip := p + 3
    writes := [⟨(Operand.reg dst : Operand 64), r⟩]
    flags := some (orFlags r) }

@[simp] theorem orR64R64Effect_components (p : BitVec 64) (dst src : BitVec 5) (s : RamState) :
    (orR64R64Effect p dst src s).components = [.reg dst, .flags, .rip] := rfl

theorem or_r64_r64_effect_step [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
    StepEffect (fun s => s.RIP = p) (codeRange p [rex, 0x09, modrm])
      (orR64R64Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) := by
  exact X86Proofs.or_r64_r64_effect_step p rex modrm hrex hmod

attribute [x86_compose] orR64R64Effect orFlags

@[x86_local] theorem orR64R64Effect_local {p : BitVec 64} {dst src : BitVec 5} :
    Effect.Local (orR64R64Effect p dst src) := by
  refine ⟨fun t t' h => ?_, fun t t' h => ?_, fun t t' h => ?_, fun t t' h i hi => ?_,
    fun t => ?_⟩
  · simp [orR64R64Effect, h.read_reg]
  · simp [orR64R64Effect, h.read_reg]
  · simp [orR64R64Effect, h.read_reg]
  · cases i <;> simp_all [orR64R64Effect, Effect.flag, StatusFlagsOutcome.get,
      StatusFlags.get, h.read_reg] <;> split <;> simp_all
  · simp [orR64R64Effect, Write.Full, Operand.Full]

end Hkdf.Proofs.Common.Instructions.Or
