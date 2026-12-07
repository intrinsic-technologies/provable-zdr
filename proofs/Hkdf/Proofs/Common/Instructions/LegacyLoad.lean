import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Decode

set_option autoImplicit false

namespace Hkdf.Proofs.Common.Instructions.LegacyLoad

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

def movR32M32LegacyEffect (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (s : RamState) : Effect :=
  { rip := p + BitVec.ofNat 64 (2 + am.tail.length)
    writes := [⟨(Operand.reg dst : Operand 64),
      ((Operand.mem (am.addr s (p + BitVec.ofNat 64 (2 + am.tail.length))) : Operand 32).read s).setWidth
        64⟩] }

theorem movR32M32LegacyEffect_components (p : BitVec 64) (dst : BitVec 5) (am : AddrMode)
    (s : RamState) : (movR32M32LegacyEffect p dst am s).components = [.reg dst, .rip] := rfl

theorem mov_r32_m32_legacy_effect_step [Bindings] (p : BitVec 64)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (2 + am.tail.length))) 4)
      (codeRange p (0x8B :: am.modrm reg :: am.tail))
      (movR32M32LegacyEffect p (gprNumber 0 0 reg) am) := by
  exact X86Proofs.mov_r32_m32_low_effect_step p reg am hv hx hb

end Hkdf.Proofs.Common.Instructions.LegacyLoad
