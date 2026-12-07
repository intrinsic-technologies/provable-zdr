import Hkdf.Proofs.Common.Instructions.Bswap

set_option autoImplicit false

namespace Hkdf.Proofs.Common.SHA256.Compression

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs
open Hkdf.Proofs.Common.Instructions

def bswap32 (x : BitVec 32) : BitVec 32 :=
  X86Proofs.bswapSpec x

theorem bswap32_byte (x : BitVec 32) (j : Nat) (hj : j < 4) :
    (bswap32 x).extractLsb' (8*j) 8 = x.extractLsb' (8*(3-j)) 8 := by
  simpa only [bswap32, bswapSpec, lane, Nat.mul_comm j 8, Nat.mul_comm (3-j) 8] using
    lane_ofLanes (n := 32) (w := 8) (fun i => lane 8 x (3-i)) j hj

theorem bswap32_operation (x : BitVec 32) :
    X86.Instructions.Operations.BSWAP 32 x = .ok (bswap32 x) := by
  exact X86Proofs.bswap_operation 32 (.inl rfl) x

theorem bswap32_operation_run {σ : Type} (s : X86.State σ) (x : BitVec 32) :
    (liftM (X86.Instructions.Operations.BSWAP 32 x) :
      X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 32)).run s =
      (.ok (bswap32 x), s) := by
  rw [bswap32_operation]
  rfl

theorem bswap_r32_form {σ : Type} [PhysicalMemory σ] (s : X86.State σ)
    (ip : BitVec 64) (ctx : Instruction_Context) (op : BitVec 8)
    (hmode : In64BitMode s) (hsize : ctx.operand_size = 32)
    (hlock : ctx.lock_prefix_present = false) :
    (X86.Instructions.BSWAP_GPRv ip ctx op).run s =
      let dst : Operand 32 := .reg (gprNumber ctx.rex_b4 ctx.rex_b3 (op.extractLsb' 0 3))
      (.ok (), writeResult s dst (bswap32 (dst.read s)) ip) := by
  have hcontext : {ctx with operand_size := 32, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.BSWAP_GPRv
  simp only [Operand.read_reg32, writeResult, Operand.write_reg32]
  spec_run [Read_GPR => readGPR32_run _ _ hmode,
    liftM => bswap32_operation_run _ _,
    Write_GPR => writeGPR32_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]

theorem bswap_r32_rex_step [Bindings] (s : RamState) (h : ReadyToStep s)
    (rex op : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
    (hop : op.toBitVec ∈ bswapOpcodes)
    (hcode : BytesAt s s.RIP [rex, 0x0f, op]) (hlow : s.RIP.toNat+3 ≤ 2^32) :
    let dst : Operand 32 := .reg (gprNumber 0 (rexB rex.toBitVec) (op.toBitVec.extractLsb' 0 3))
    X86.Machine.step s = some (.next (afterStep s 3 fun t =>
      writeResult t dst (bswap32 (dst.read t)) (BitVec.add s.RIP 3#64))) := by
  have hf : (Mem_Fetch (BitVec.add s.RIP 2#64) 8).run (afterFetches (beforeFetch s) 3) =
      (.ok op.toBitVec, afterFetches (beforeFetch s) 4) :=
    memFetch_run_of_bytesAt (beforeFetch s) 3 h.fetchReady hcode hlow 2 (by simp) (by decide)
  have hmode : In64BitMode (afterFetches (beforeFetch s) 4) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hfeatures : DecoderFeatures (afterFetches (beforeFetch s) 4) :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ h.features
  have hd := decodeLegacy1_bswap_dispatch _ _ _ (rexContext s.DS rex.toBitVec)
    op.toBitVec hop rfl hmode hf
  rw [decodeLegacy1Opcode_bswap _ _ _ _ hmode hfeatures,
    bswap_r32_form _ _ _ _ hmode (hrex.operand_size s.DS) rfl,
    show BitVec.add (BitVec.add s.RIP 2#64) 1#64 = BitVec.add s.RIP 3#64 from
      BitVec.add_assoc s.RIP 2#64 1#64] at hd
  have hop' : op ≠ 0x38 ∧ op ≠ 0x3a := by
    simp only [bswapOpcodes, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with h | h | h | h | h | h | h | h <;>
      (have hh := congrArg UInt8.ofBitVec h
       simp only [UInt8.ofBitVec_toBitVec] at hh
       rw [hh]
       decide +kernel)
  apply eq_of_finishDecoded (fun t : RamState => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_rex_legacy1 s _ h rex op [] hrex.rexPrefix hop' hcode hlow hd
    (hmode.of_cs_lma_eq rfl rfl)

theorem bswap_r32_step [Bindings] (s : RamState) (h : ReadyToStep s)
    (op : UInt8)
    (hop : op.toBitVec ∈ bswapOpcodes)
    (hcode : BytesAt s s.RIP [0x0f, op]) (hlow : s.RIP.toNat+2 ≤ 2^32) :
    let dst : Operand 32 := .reg (gprNumber 0 0 (op.toBitVec.extractLsb' 0 3))
    X86.Machine.step s = some (.next (afterStep s 2 fun t =>
      writeResult t dst (bswap32 (dst.read t)) (BitVec.add s.RIP 2#64))) := by
  have hf : (Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (afterFetches (beforeFetch s) 2) =
      (.ok op.toBitVec, afterFetches (beforeFetch s) 3) :=
    memFetch_run_of_bytesAt (beforeFetch s) 2 h.fetchReady hcode hlow 1 (by simp) (by decide)
  have hmode : In64BitMode (afterFetches (beforeFetch s) 3) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hfeatures : DecoderFeatures (afterFetches (beforeFetch s) 3) :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ h.features
  have hd := decodeLegacy1_bswap_dispatch _ _ _ (legacyContext s.DS)
    op.toBitVec hop rfl hmode hf
  rw [decodeLegacy1Opcode_bswap _ _ _ _ hmode hfeatures,
    bswap_r32_form _ _ _ _ hmode (legacyContext_operand_size s.DS) rfl,
    show BitVec.add (BitVec.add s.RIP 1#64) 1#64 = BitVec.add s.RIP 2#64 from
      BitVec.add_assoc s.RIP 1#64 1#64] at hd
  have hop' : op ≠ 0x38 ∧ op ≠ 0x3a := by
    simp only [bswapOpcodes, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with h | h | h | h | h | h | h | h <;>
      (have hh := congrArg UInt8.ofBitVec h
       simp only [UInt8.ofBitVec_toBitVec] at hh
       rw [hh]
       decide +kernel)
  apply eq_of_finishDecoded (fun t : RamState => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_none_legacy1 s _ h op [] hop' hcode hlow hd
    (hmode.of_cs_lma_eq rfl rfl)

def encodeBswapR32 (dst : BitVec 4) : List UInt8 :=
  let op := UInt8.ofNat (0xc8 + dst.toNat % 8)
  if dst.toNat < 8 then [0x0f, op] else [0x41, 0x0f, op]

theorem encodeBswapR32_spec (dst : BitVec 4) :
    (∃ op, encodeBswapR32 dst = [0x0f, op] ∧ op.toBitVec ∈ bswapOpcodes ∧
      gprNumber 0 0 (op.toBitVec.extractLsb' 0 3) = dst.setWidth 5) ∨
    (∃ rex op, encodeBswapR32 dst = [rex, 0x0f, op] ∧ RexNoWPrefix rex.toBitVec ∧
      op.toBitVec ∈ bswapOpcodes ∧
      gprNumber 0 (rexB rex.toBitVec) (op.toBitVec.extractLsb' 0 3) = dst.setWidth 5) := by
  by_cases hlow : dst.toNat < 8
  · refine .inl ⟨_, ite_eq_left hlow, ?_⟩
    revert dst
    decide +kernel
  · refine .inr ⟨_, _, ite_eq_right hlow, ?_⟩
    unfold RexNoWPrefix
    revert dst
    decide +kernel

def bswapR32Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (s : RamState) : Effect :=
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      (bswap32 ((Operand.reg dst : Operand 32).read s)).setWidth 64⟩] }

theorem bswapR32Effect_components (p : BitVec 64) (len : Nat) (dst : BitVec 5)
    (s : RamState) : (bswapR32Effect p len dst s).components = [.reg dst, .rip] := rfl

theorem bswap_r32_effect_step_of_bytes [Bindings] (p : BitVec 64) (op : UInt8)
    (hop : op.toBitVec ∈ bswapOpcodes) :
    StepEffect (fun s => s.RIP = p) (codeRange p [0x0f, op])
      (bswapR32Effect p 2 (gprNumber 0 0 (op.toBitVec.extractLsb' 0 3))) := by
  rintro s h hc rfl
  refine ⟨_, bswap_r32_step s h op hop hc.bytesAt (hc.low (by simp) (by simp)),
    ReadyToStep.afterStep_writeResult h 2 _ _ _,
    ⟨afterStep_writeResult_rip h 2 _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResult s 2 _ _ _⟩⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep]
  simp only [Operand.read_writeResult_self32, Operand.read_afterFetches,
    Operand.read_beforeFetch]

theorem bswap_r32_rex_effect_step_of_bytes [Bindings] (p : BitVec 64) (rex op : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hop : op.toBitVec ∈ bswapOpcodes) :
    StepEffect (fun s => s.RIP = p) (codeRange p [rex, 0x0f, op])
      (bswapR32Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (op.toBitVec.extractLsb' 0 3))) := by
  rintro s h hc rfl
  refine ⟨_, bswap_r32_rex_step s h rex op hrex hop hc.bytesAt (hc.low (by simp) (by simp)),
    ReadyToStep.afterStep_writeResult h 3 _ _ _,
    ⟨afterStep_writeResult_rip h 3 _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResult s 3 _ _ _⟩⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep]
  simp only [Operand.read_writeResult_self32, Operand.read_afterFetches,
    Operand.read_beforeFetch]

theorem bswap_r32_effect_step [Bindings] (p : BitVec 64) (dst : BitVec 4) :
    StepEffect (fun s => s.RIP = p) (codeRange p (encodeBswapR32 dst))
      (bswapR32Effect p (encodeBswapR32 dst).length (dst.setWidth 5)) := by
  rcases encodeBswapR32_spec dst with ⟨op, hcode, hop, hdst⟩ |
    ⟨rex, op, hcode, hrex, hop, hdst⟩
  · rw [hcode, ← hdst]
    exact bswap_r32_effect_step_of_bytes p op hop
  · rw [hcode, ← hdst]
    exact bswap_r32_rex_effect_step_of_bytes p rex op hrex hop

attribute [x86_compose] bswapR32Effect

@[x86_local] theorem bswapR32Effect_local (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    Effect.Local (bswapR32Effect p len dst) := by
  refine ⟨fun t t' h => ?_, fun t t' h => ?_, fun t t' h => ?_, fun t t' h i hi => ?_,
    fun t => ?_⟩
  · rfl
  · simp [bswapR32Effect, h.read_reg]
  · rfl
  · exact congrArg some hi
  · simp [bswapR32Effect, Write.Full, Operand.Full]
end Hkdf.Proofs.Common.SHA256.Compression
