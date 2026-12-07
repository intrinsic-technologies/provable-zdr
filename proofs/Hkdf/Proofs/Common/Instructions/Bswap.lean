import X86Proofs.Instructions.Bswap.Generated.R.Triple
import X86Proofs.Step.Escape
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Program.Compose

set_option autoImplicit false

namespace Hkdf.Proofs.Common.Instructions

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

def bswap64 (x : BitVec 64) : BitVec 64 :=
  X86Proofs.bswapSpec x

theorem bswap64_byte (x : BitVec 64) (j : Nat) (hj : j < 8) :
    (bswap64 x).extractLsb' (8*j) 8 = x.extractLsb' (8*(7-j)) 8 := by
  simpa only [bswap64, bswapSpec, lane, Nat.mul_comm j 8, Nat.mul_comm (7-j) 8] using
    lane_ofLanes (n := 64) (w := 8) (fun i => lane 8 x (7-i)) j hj

set_option maxHeartbeats 800000 in
theorem decodeLegacy1_bswap_dispatch [Bindings] (s u : RamState) (ip : BitVec 64)
    (ctx : Instruction_Context) (op : BitVec 8) (hop : op ∈ bswapOpcodes)
    (hrex2 : ctx.rex2_prefix_present = false) (hmode : In64BitMode u)
    (hfetch : (Mem_Fetch ip 8).run s = (.ok op, u)) :
    (Decode_Legacy_1 ip ctx).run s =
      some ((Decode_Legacy_1_Opcode_C8 ip ctx op).run u) := by
  exact X86Proofs.decodeLegacy1_run_of_bswapOpcode s u ip ctx hrex2 hmode op hop hfetch

theorem decodeLegacy1Opcode_bswap [Bindings] (s : RamState) (ip : BitVec 64)
    (ctx : Instruction_Context) (op : BitVec 8)
    (hmode : In64BitMode s) (hf : DecoderFeatures s) :
    (Decode_Legacy_1_Opcode_C8 ip ctx op).run s =
      (X86.Instructions.BSWAP_GPRv (BitVec.add ip 1#64) ctx op).run s := by
  exact X86Proofs.decodeLegacy1OpcodeC8_run_of_bswap s ip ctx op hmode hf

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
    StepEffect (fun s => s.RIP=p) (codeRange p [rex,0x0f,op])
      (bswapR64Effect p (gprNumber 0 (rexB rex.toBitVec) (op.toBitVec.extractLsb' 0 3))) := by
  apply X86Proofs.bswap_r64_effect_step p rex hrex op
  have byteOpcodes (b : UInt8) : b.toBitVec ∈ bswapOpcodes →
      b ∈ [0xc8,0xc9,0xca,0xcb,0xcc,0xcd,0xce,0xcf] := by
    revert b
    decide +kernel
  exact byteOpcodes op hop

theorem bswap_r64_effect_step [Bindings] (p : BitVec 64) (dst : BitVec 4) :
    StepEffect (fun s => s.RIP=p) (codeRange p (encodeBswapR64 dst))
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
  · simp [bswapR64Effect, h.read_reg]
  · rfl
  · exact congrArg some hi
  · simp [bswapR64Effect, Write.Full, Operand.Full]

end Hkdf.Proofs.Common.Instructions
