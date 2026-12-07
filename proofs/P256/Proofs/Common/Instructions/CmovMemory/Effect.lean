import P256.Proofs.Common.Instructions.CmovMemory.Step

set_option autoImplicit false

open X86Proofs

namespace P256.Proofs.Common.Instructions

open X86 X86.Machine X86.UserProcess

def cmovR32M32Effect (p : BitVec 64) (len : Nat) (cc : BitVec 4) (dst : BitVec 5)
    (am : AddrMode) (s : RamState) : Effect :=
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      (cmovR32M32Value cc dst (am.addr s (p + BitVec.ofNat 64 len)) s).setWidth 64⟩] }

theorem cmov_r32_m32_effect_step [Bindings] (p : BitVec 64)
    (op : UInt8) (hop : op = 0x42 ∨ op = 0x44 ∨ op = 0x45)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (3 + am.tail.length))) 4)
      (codeRange p (0x0f :: op :: am.modrm reg :: am.tail))
      (cmovR32M32Effect p (3 + am.tail.length) (op.toBitVec.extractLsb' 0 4)
        (gprNumber 0 0 reg) am) := by
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp only [List.length_cons]; omega)
    simp only [List.length_cons] at this
    omega
  refine ⟨_, cmov_r32_m32_step s h op hop reg am hv hx hb hcode.bytesAt hlow hread,
    ReadyToStep.afterStep_load h _ _ _ _,
    ⟨afterStep_load_rip h _ _ _ _, ?_, trivial, AgreesExcept.afterStep_load s _ _ _ _⟩⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep, Operand.read_writeResult_self32]
  rfl

theorem cmov_r32_m32_rex_effect_step [Bindings] (p : BitVec 64) (rex op : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hop : op = 0x42 ∨ op = 0x44 ∨ op = 0x45)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 4)
      (codeRange p (rex :: 0x0f :: op :: am.modrm reg :: am.tail))
      (cmovR32M32Effect p (4 + am.tail.length) (op.toBitVec.extractLsb' 0 4)
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp only [List.length_cons]; omega)
    simp only [List.length_cons] at this
    omega
  refine ⟨_, cmov_r32_m32_rex_step s h rex op hrex hop reg am hv hx hb hcode.bytesAt hlow hread,
    ReadyToStep.afterStep_load h _ _ _ _,
    ⟨afterStep_load_rip h _ _ _ _, ?_, trivial, AgreesExcept.afterStep_load s _ _ _ _⟩⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep, Operand.read_writeResult_self32]
  rfl

end P256.Proofs.Common.Instructions
