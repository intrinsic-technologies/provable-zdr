import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Step.Decode.Legacy1OpcodeB6
import X86Proofs.Instructions.Movzx.Generated.RM8.Decode
import X86Proofs.Instructions.Movzx.Operation
import X86Proofs.Program.ReadWrite.WriteResult
import X86Proofs.Program.Effect

set_option autoImplicit false

namespace Hkdf.Proofs.Common.Memory.Fill

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

def movzxEcxsilEffect (p : BitVec 64) (s : RamState) : Effect :=
  { rip := p + 4
    writes := [⟨(Operand.reg 1 : Operand 64),
      ((Operand.reg 6 : Operand 64).read s).setWidth 8 |>.setWidth 64⟩] }

theorem movzx_ecx_sil_effect_step [Bindings] (p : BitVec 64) :
    StepEffect (fun s => s.RIP = p) (codeRange p [0x40, 0x0f, 0xb6, 0xce])
      (movzxEcxsilEffect p) := by
  exact X86Proofs.movzx_r32_r8_rex_effect_step p 0x40 (by simp [RexNoWPrefix]) 0xce rfl

end Hkdf.Proofs.Common.Memory.Fill
