import X86Proofs.Instructions.Bswap.Generated.R.Triple
import X86Proofs.Step.Escape
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Program.Compose

set_option autoImplicit false

namespace P256.Proofs.Common.Instructions

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

def bswap64 (x : BitVec 64) : BitVec 64 :=
  immPartial (fun i => x.extractLsb' ((7-i)*8) 8) 8

theorem bswap64_byte (x : BitVec 64) (j : Nat) (hj : j < 8) :
    (bswap64 x).extractLsb' (8*j) 8 = x.extractLsb' (8*(7-j)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  have hkj : 8*j+k < 64 := by omega
  rw [bswap64, immPartial_getLsbD _ _ _ hkj]
  simp only [show 8*j+k < 8*8 from hkj, decide_true, Bool.true_and,
    show (8*j+k)/8 = j by omega, show (8*j+k)%8 = k by omega,
    BitVec.getLsbD_extractLsb', hk, Nat.mul_comm (7-j) 8]

theorem bswap64_bswap64 (x : BitVec 64) : bswap64 (bswap64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h := bswap64_byte (bswap64 x) (k/8) (by omega)
  rw [bswap64_byte x (7-k/8) (by omega), show 7-(7-k/8)=k/8 by omega] at h
  have hb := congrArg (fun v => v.getLsbD (k%8)) h
  simpa only [BitVec.getLsbD_extractLsb', show k%8 < 8 by omega, decide_true,
    Bool.true_and, show 8*(k/8)+k%8=k by omega] using hb

theorem bswap64_eq_spec (x : BitVec 64) : bswap64 x = X86Proofs.bswapSpec x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [bswap64, immPartial_getLsbD _ _ _ hk, X86Proofs.bswapSpec, getLsbD_ofLanes _ _ hk]
  simp [hk, lane, Nat.mul_comm]

def encodeBswapR64 (dst : BitVec 4) : List UInt8 :=
  [UInt8.ofNat (0x48+dst.toNat/8), 0x0f, UInt8.ofNat (0xc8+dst.toNat%8)]

theorem encodeBswapR64_spec (dst : BitVec 4) : ∃ rex op,
    encodeBswapR64 dst = [rex,0x0f,op] ∧ RexWPrefix rex.toBitVec ∧
      op.toBitVec ∈ bswapOpcodes ∧
      gprNumber 0 (rexB rex.toBitVec) (op.toBitVec.extractLsb' 0 3) = dst.setWidth 5 := by
  refine ⟨_, _, rfl, ?_⟩
  unfold RexWPrefix
  revert dst
  decide +kernel

def bswapR64Effect (p : BitVec 64) (dst : BitVec 5) (s : RamState) : Effect :=
  { rip := p+3
    writes := [⟨(Operand.reg dst : Operand 64), bswap64 ((Operand.reg dst : Operand 64).read s)⟩] }

theorem bswap_r64_effect_step_of_bytes [Bindings] (p : BitVec 64) (rex op : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hop : op.toBitVec ∈ bswapOpcodes) :
    StepEffect (fun (s : X86.Machine.RamState) => s.RIP=p) (codeRange p [rex,0x0f,op])
      (bswapR64Effect p (gprNumber 0 (rexB rex.toBitVec) (op.toBitVec.extractLsb' 0 3))) := by
  have opcode : op ∈ [0xC8, 0xC9, 0xCA, 0xCB, 0xCC, 0xCD, 0xCE, 0xCF] := by
    revert hop
    clear hrex
    revert op
    decide +kernel
  have same (r : BitVec 5) :
      bswapR64Effect p r = X86Proofs.bswapR64Effect (τ := Ram) p 3 r := by
    funext s
    simp only [bswapR64Effect, X86Proofs.bswapR64Effect, bswap64_eq_spec] <;> rfl
  rw [same]
  exact X86Proofs.bswap_r64_effect_step p rex hrex op opcode

theorem bswap_r64_effect_step [Bindings] (p : BitVec 64) (dst : BitVec 4) :
    StepEffect (fun (s : X86.Machine.RamState) => s.RIP=p) (codeRange p (encodeBswapR64 dst))
      (bswapR64Effect p (dst.setWidth 5)) := by
  obtain ⟨rex,op,hcode,hrex,hop,hdst⟩ := encodeBswapR64_spec dst
  rw [hcode, ← hdst]
  exact bswap_r64_effect_step_of_bytes p rex op hrex hop

attribute [x86_compose] bswapR64Effect

@[x86_local] theorem bswapR64Effect_local (p : BitVec 64) (dst : BitVec 5) :
    Effect.Local (bswapR64Effect p dst) := by
  refine ⟨fun t t' h => ?_, fun t t' h => ?_, fun t t' h => ?_, fun t t' h i hi => ?_,
    fun t => ?_⟩
  · rfl
  · simp [bswapR64Effect, h.gpr]
  · rfl
  · exact congrArg some hi
  · simp [bswapR64Effect, Write.Full, Operand.Full]

end P256.Proofs.Common.Instructions
