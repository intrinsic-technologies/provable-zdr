import X86Proofs.Instructions.Cmp.Generated.RM.Triple

set_option autoImplicit false

namespace Hkdf.Proofs.Common.Encoding.Parser.LengthCheck

open X86Proofs X86 X86.Machine X86.UserProcess X86.Helpers

def cmpR64M64Effect (p : BitVec 64) (len : Nat) (src : BitVec 5)
    (addr : RamState → BitVec 64) (s : RamState) : Effect :=
  { rip := p + BitVec.ofNat 64 len
    flags := some (.ofStatusFlags
      (cmpSpec ((Operand.reg src : Operand 64).read s)
        ((Operand.mem (addr s) : Operand 64).read s))) }

theorem cmp_r64_m64_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (3 + am.tail.length))) 8)
      (codeRange p (rex :: 0x3b :: am.modrm reg :: am.tail))
      (cmpR64M64Effect p (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg)
        (fun s => am.addr s (p + BitVec.ofNat 64 (3 + am.tail.length)))) := by
  exact X86Proofs.cmp_r64_m64_effect_step p rex hrex reg am hv hx hb

end Hkdf.Proofs.Common.Encoding.Parser.LengthCheck
