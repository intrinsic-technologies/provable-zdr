import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Certificates.ChatCode.ReachExt
import ProvableZdr.Llama2c.Certificates.ChatCode.DeadRspNeutral
import ProvableZdr.Llama2c.Certificates.ChatCode.EpilogueFp
import ProvableZdr.Llama2c.Img.Fn.printf_core.Instrs
import ProvableZdr.Llama2c.Img.Instrs

/-! Concrete `printf_core` certificates for the three new closure mechanisms:
    1. `DeadRspNeutral` on blocks `[54, 109, 560, 565, 566]` (depth 328).
    2. `DeadJumpOk` on the 7 live-RSP `jcc` predecessors `[96, 106, 118, 554, 555, 559, 562]`.
    3. `EpilogueFpBlock` on `b567` (`lea -0x28(%rbp), %rsp`, `fpOff = 8`, `fpDelta = 40`,
       tail depths `[48, 48, 40, 32, 24, 16, 8, 0]`).
    4. Generic `ThreadAt` RBP discharge lemma at `b567` (`index = 0`); the
       `Fmt.Print.{CoreFrame,SavedFrame}` discharge specializations live in
       `PrintfCoreRbp.lean`.
-/

namespace ProvableZdr.Llama2c.Certificates.ChatCode.PrintfCoreClosure

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Closure
open ProvableZdr.Llama2c.Certificates.ChatCode.Block
open ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
open ProvableZdr.Llama2c.Certificates.ChatCode.ReachExt
open ProvableZdr.Llama2c.Certificates.ChatCode.DeadRspNeutral
open ProvableZdr.Llama2c.Certificates.ChatCode.EpilogueFp

/-- Boolean predicate marking the 5 `DeadRspNeutral` blocks of `printf_core`. -/
def printfCoreNeutralBool (b : Nat) : Bool :=
  b == 54 || b == 109 || b == 560 || b == 565 || b == 566

/-- Boolean predicate marking all 6 reachable dead-RSP non-dead blocks of
    `printf_core`: the 5 `DeadRspNeutral` blocks plus epilogue `b567`. -/
def printfCoreDeadTargetBool (b : Nat) : Bool :=
  printfCoreNeutralBool b || b == 567

/-! ## 1. `DeadRspNeutral` certificates for `[54, 109, 560, 565, 566]` -/

theorem printfCore_b54_neutral :
    DeadRspNeutral chatMaxDepth chatDepth "printf_core" 54 code
      (Fn.printf_core.instrs_b54 place_printf_core) := by
  refine ⟨by decide, ?_⟩
  change NeutralInstrs chatDepth "printf_core" code 328
    (Fn.printf_core.instrs_b54 place_printf_core)
  unfold Fn.printf_core.instrs_b54
  apply NeutralInstrs.cons
  · -- instr 0: mov dword ptr [rax], 0x4b
    unfold Fn.printf_core.o_b54_0
    have f0 : InstrFacts (σ := KernelData) (place_printf_core.pc Fn.printf_core.code 185)
        (ForAllInputs (DataStorePre (place_printf_core.pc Fn.printf_core.code 185)
          (fun s => AddrMode.addr (.base 0 .none) s ((place_printf_core.pc Fn.printf_core.code 185) + BitVec.ofNat 64 6)) 4))
        (movM32Imm32Effect (place_printf_core.pc Fn.printf_core.code 185) 6 (.base 0 .none) 0x4b)
        [.gpr 0] [] [.rip] :=
      (movM32Imm32Effect_footprint (place_printf_core.pc Fn.printf_core.code 185) 6 (.base 0 .none) 0x4b).facts
        (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl))
    apply stepPreservesRsp_of_exec f0
    · intro blockCode
      exact engine_runsEffect_of_facts (code := code) (blockCode := blockCode)
        (ib := [0xC7, 0x00, 0x4B, 0x00, 0x00, 0x00]) f0
        (fun tsc pf => StepEffectAt.of_models (fun _ => mov_m32_imm32_effect_step_data
          (place_printf_core.pc Fn.printf_core.code 185) (.base 0 .none)
          (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x4b) tsc pf)
        (fun tsc pf => StepExactAt.of_models (fun _ => mov_m32_imm32_effect_exact_data
          (place_printf_core.pc Fn.printf_core.code 185) (.base 0 .none)
          (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x4b) tsc pf)
        (by kernel_decide) (by kernel_decide) (by kernel_decide)
    · kernel_decide
    · decide
  · -- last: jmp rel32 -> b566
    apply NeutralInstrs.last
    · apply jmp_lastPreservesRsp (len := 5) (off := BitVec.signExtend 64 (0x26a9 : BitVec 32))
      · intro blockCode
        exact engine_runsEffect_models (L := []) (code := code) (blockCode := blockCode)
          (ib := [0xE9, 0xA9, 0x26, 0x00, 0x00])
          (fun hl => jmp_rel32_effect_step_data (place_printf_core.pc Fn.printf_core.code 186) 0x26a9 (by rw [hl]; decide))
          (fun hl => jmp_rel32_effect_exact_data (place_printf_core.pc Fn.printf_core.code 186) 0x26a9 (by rw [hl]; decide))
          (fun _ _ h _ _ _ _ => h) (fun _ _ => by kernel_rfl)
          (by kernel_decide) (by kernel_decide) (by kernel_decide)
      · intro s h _ _
        exact h
    · intro v k
      simp [Fn.printf_core.t_b54, Block.eval, Terminator.eval, Edge.eval]
      rfl

theorem printfCore_b109_neutral :
    DeadRspNeutral chatMaxDepth chatDepth "printf_core" 109 code
      (Fn.printf_core.instrs_b109 place_printf_core) := by
  refine ⟨by decide, ?_⟩
  change NeutralInstrs chatDepth "printf_core" code 328
    (Fn.printf_core.instrs_b109 place_printf_core)
  unfold Fn.printf_core.instrs_b109
  apply NeutralInstrs.cons
  · -- instr 0: xor r8d, r8d ([0x45, 0x31, 0xC0])
    have f0 : InstrFacts (σ := KernelData) (place_printf_core.pc Fn.printf_core.code 360)
        (fun s => s.RIP = place_printf_core.pc Fn.printf_core.code 360)
        (xorR32R32Effect (place_printf_core.pc Fn.printf_core.code 360) 3 8 8)
        [] [] [.reg 8, .flags, .rip] :=
      (xorR32R32Effect_self_footprint (place_printf_core.pc Fn.printf_core.code 360) 3 8).facts pre_rip
    apply stepPreservesRsp_of_pureFacts f0
    · intro blockCode
      exact engine_runsEffect_of_facts (code := code) (blockCode := blockCode)
        (ib := [0x45, 0x31, 0xC0]) f0
        (fun tsc pf => StepEffectAt.of_model (xor_r32_r32_rex_effect_step
          (place_printf_core.pc Fn.printf_core.code 360) 0x45 0xc0
          (by kernel_decide) (by kernel_decide)) tsc pf)
        (fun tsc pf => StepExactAt.of_model (xor_r32_r32_rex_effect_exact
          (place_printf_core.pc Fn.printf_core.code 360) 0x45 0xc0
          (by kernel_decide) (by kernel_decide)) tsc pf)
        (by kernel_decide) (by kernel_decide) (by kernel_decide)
    · intro s c hc x
      simp only [xorR32R32Effect, Effect.components, List.map_cons, List.map_nil,
        Write.component_reg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (rfl | rfl) | rfl <;> exact fun h => nomatch h
    · decide
  · -- last: jmp rel32 -> b567
    apply NeutralInstrs.last
    · apply jmp_lastPreservesRsp (len := 5) (off := BitVec.signExtend 64 (0x233d : BitVec 32))
      · intro blockCode
        exact engine_runsEffect_models (L := []) (code := code) (blockCode := blockCode)
          (ib := [0xE9, 0x3D, 0x23, 0x00, 0x00])
          (fun hl => jmp_rel32_effect_step_data (place_printf_core.pc Fn.printf_core.code 361) 0x233d (by rw [hl]; decide))
          (fun hl => jmp_rel32_effect_exact_data (place_printf_core.pc Fn.printf_core.code 361) 0x233d (by rw [hl]; decide))
          (fun _ _ h _ _ _ _ => h) (fun _ _ => by kernel_rfl)
          (by kernel_decide) (by kernel_decide) (by kernel_decide)
      · intro s h _ _
        exact h
    · intro v k
      simp [Fn.printf_core.t_b109, Block.eval, Terminator.eval, Edge.eval]
      rfl

theorem printfCore_b560_neutral :
    DeadRspNeutral chatMaxDepth chatDepth "printf_core" 560 code
      (Fn.printf_core.instrs_b560 place_printf_core) := by
  refine ⟨by decide, ?_⟩
  change NeutralInstrs chatDepth "printf_core" code 328
    (Fn.printf_core.instrs_b560 place_printf_core)
  unfold Fn.printf_core.instrs_b560
  apply NeutralInstrs.cons
  · -- instr 0: mov r8d, 1 ([0x41, 0xB8, 0x01, 0x00, 0x00, 0x00])
    have f0 : InstrFacts (σ := KernelData) (place_printf_core.pc Fn.printf_core.code 2126)
        (fun s => s.RIP = place_printf_core.pc Fn.printf_core.code 2126)
        (movR32Imm32Effect (place_printf_core.pc Fn.printf_core.code 2126) 6 8 0x1)
        [] [] [.reg 8, .rip] :=
      (movR32Imm32Effect_footprint (place_printf_core.pc Fn.printf_core.code 2126) 6 8 0x1).facts pre_rip
    apply stepPreservesRsp_of_pureFacts f0
    · intro blockCode
      exact engine_runsEffect_of_facts (code := code) (blockCode := blockCode)
        (ib := [0x41, 0xB8, 0x01, 0x00, 0x00, 0x00]) f0
        (fun tsc pf => StepEffectAt.of_model (mov_r32_imm32_rex_effect_step
          (place_printf_core.pc Fn.printf_core.code 2126) 0x41 0xb8
          (by kernel_decide) (by kernel_decide) 0x1) tsc pf)
        (fun tsc pf => StepExactAt.of_model (mov_r32_imm32_rex_effect_exact
          (place_printf_core.pc Fn.printf_core.code 2126) 0x41 0xb8
          (by kernel_decide) (by kernel_decide) 0x1) tsc pf)
        (by kernel_decide) (by kernel_decide) (by kernel_decide)
    · intro s c hc x
      simp only [movR32Imm32Effect, Effect.components, List.map_cons, List.map_nil,
        Write.component_reg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact fun h => nomatch h
    · decide
  · -- last: jmp rel8 -> b567
    apply NeutralInstrs.last
    · apply jmp_lastPreservesRsp (len := 2) (off := BitVec.signExtend 64 (0x45 : BitVec 8))
      · intro blockCode
        exact engine_runsEffect_models (L := []) (code := code) (blockCode := blockCode)
          (ib := [0xEB, 0x45])
          (fun hl => jmp_rel8_effect_step_data (place_printf_core.pc Fn.printf_core.code 2127) 0x45 (by rw [hl]; decide))
          (fun hl => jmp_rel8_effect_exact_data (place_printf_core.pc Fn.printf_core.code 2127) 0x45 (by rw [hl]; decide))
          (fun _ _ h _ _ _ _ => h) (fun _ _ => by kernel_rfl)
          (by kernel_decide) (by kernel_decide) (by kernel_decide)
      · intro s h _ _
        exact h
    · intro v k
      simp [Fn.printf_core.t_b560, Block.eval, Terminator.eval, Edge.eval]
      rfl

theorem printfCore_b565_neutral :
    DeadRspNeutral chatMaxDepth chatDepth "printf_core" 565 code
      (Fn.printf_core.instrs_b565 place_printf_core) := by
  refine ⟨by decide, ?_⟩
  change NeutralInstrs chatDepth "printf_core" code 328
    (Fn.printf_core.instrs_b565 place_printf_core)
  unfold Fn.printf_core.instrs_b565
  apply NeutralInstrs.last
  · -- last: mov dword ptr [rax], 0x16 -> b566
    unfold Fn.printf_core.t_b565
    have f0 : InstrFacts (σ := KernelData) (place_printf_core.pc Fn.printf_core.code 2136)
        (ForAllInputs (DataStorePre (place_printf_core.pc Fn.printf_core.code 2136)
          (fun s => AddrMode.addr (.base 0 .none) s ((place_printf_core.pc Fn.printf_core.code 2136) + BitVec.ofNat 64 6)) 4))
        (movM32Imm32Effect (place_printf_core.pc Fn.printf_core.code 2136) 6 (.base 0 .none) 0x16)
        [.gpr 0] [] [.rip] :=
      (movM32Imm32Effect_footprint (place_printf_core.pc Fn.printf_core.code 2136) 6 (.base 0 .none) 0x16).facts
        (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl))
    apply lastPreservesRsp_of_exec f0
    · intro blockCode
      exact engine_runsEffect_of_facts (code := code) (blockCode := blockCode)
        (ib := [0xC7, 0x00, 0x16, 0x00, 0x00, 0x00]) f0
        (fun tsc pf => StepEffectAt.of_models (fun _ => mov_m32_imm32_effect_step_data
          (place_printf_core.pc Fn.printf_core.code 2136) (.base 0 .none)
          (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x16) tsc pf)
        (fun tsc pf => StepExactAt.of_models (fun _ => mov_m32_imm32_effect_exact_data
          (place_printf_core.pc Fn.printf_core.code 2136) (.base 0 .none)
          (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x16) tsc pf)
        (by kernel_decide) (by kernel_decide) (by kernel_decide)
    · kernel_decide
    · decide
  · intro v k
    unfold Fn.printf_core.t_b565
    simp only [Block.eval]
    cases (dialect code).eval _ _ k with
    | none => exact trivial
    | some _ => simp only [Terminator.eval, Edge.eval]; rfl

theorem printfCore_b566_neutral :
    DeadRspNeutral chatMaxDepth chatDepth "printf_core" 566 code
      (Fn.printf_core.instrs_b566 place_printf_core) := by
  refine ⟨by decide, ?_⟩
  change NeutralInstrs chatDepth "printf_core" code 328
    (Fn.printf_core.instrs_b566 place_printf_core)
  unfold Fn.printf_core.instrs_b566
  apply NeutralInstrs.last
  · -- last: mov r8d, -1 -> b567
    have f0 : InstrFacts (σ := KernelData) (place_printf_core.pc Fn.printf_core.code 2137)
        (fun s => s.RIP = place_printf_core.pc Fn.printf_core.code 2137)
        (movR32Imm32Effect (place_printf_core.pc Fn.printf_core.code 2137) 6 8 0xffffffff)
        [] [] [.reg 8, .rip] :=
      (movR32Imm32Effect_footprint (place_printf_core.pc Fn.printf_core.code 2137) 6 8 0xffffffff).facts pre_rip
    apply lastPreservesRsp_of_pureFacts f0
    · intro blockCode
      exact engine_runsEffect_of_facts (code := code) (blockCode := blockCode)
        (ib := [0x41, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF]) f0
        (fun tsc pf => StepEffectAt.of_model (mov_r32_imm32_rex_effect_step
          (place_printf_core.pc Fn.printf_core.code 2137) 0x41 0xb8
          (by kernel_decide) (by kernel_decide) 0xffffffff) tsc pf)
        (fun tsc pf => StepExactAt.of_model (mov_r32_imm32_rex_effect_exact
          (place_printf_core.pc Fn.printf_core.code 2137) 0x41 0xb8
          (by kernel_decide) (by kernel_decide) 0xffffffff) tsc pf)
        (by kernel_decide) (by kernel_decide) (by kernel_decide)
    · intro s c hc x
      simp only [movR32Imm32Effect, Effect.components, List.map_cons, List.map_nil,
        Write.component_reg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact fun h => nomatch h
    · decide
  · intro v k
    unfold Fn.printf_core.t_b566
    simp only [Block.eval, dialect, OpOn.eval_out_kernel]
    cases (OpOn.exec _ _ _ _).eval code _ k with
    | none => exact trivial
    | some _ => simp only [Terminator.eval, Edge.eval]; rfl

/-! ## 2. `DeadJumpOk` certificates for the 7 live-RSP `jcc` predecessors -/

theorem printfCore_b96_deadJump :
    DeadJumpOk (fun b' => printfCoreDeadTargetBool b' = true) code
      (Fn.printf_core.instrs_b96 place_printf_core) := by
  unfold Fn.printf_core.instrs_b96 Fn.printf_core.t_b96
  apply DeadJumpOk.of_condBr_keepRsp (i := 4) _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply jcc_lastPreservesRsp (len := 6) (cc := 5) (off := BitVec.signExtend 64 (0x23f9 : BitVec 32))
  · intro blockCode
    exact engine_runsEffect_models (L := []) (code := code) (blockCode := blockCode)
      (ib := [0x0F, 0x85, 0xF9, 0x23, 0x00, 0x00])
      (fun _ => jcc_rel32_effect_step (place_printf_core.pc Fn.printf_core.code 318) 5 0x23f9)
      (fun _ => jcc_rel32_effect_exact (place_printf_core.pc Fn.printf_core.code 318) 5 0x23f9)
      (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩)
      (fun _ _ => by kernel_rfl) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  · intro s h _ _
    exact ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩

theorem printfCore_b106_deadJump :
    DeadJumpOk (fun b' => printfCoreDeadTargetBool b' = true) code
      (Fn.printf_core.instrs_b106 place_printf_core) := by
  unfold Fn.printf_core.instrs_b106 Fn.printf_core.t_b106
  apply DeadJumpOk.of_condBr_keepRsp (i := 4) _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply jcc_lastPreservesRsp (len := 2) (cc := 4) (off := BitVec.signExtend 64 (0x23 : BitVec 8))
  · intro blockCode
    exact engine_runsEffect_models (L := []) (code := code) (blockCode := blockCode)
      (ib := [0x74, 0x23])
      (fun _ => jcc_rel8_effect_step (place_printf_core.pc Fn.printf_core.code 353) 4 0x23)
      (fun _ => jcc_rel8_effect_exact (place_printf_core.pc Fn.printf_core.code 353) 4 0x23)
      (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩)
      (fun _ _ => by kernel_rfl) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  · intro s h _ _
    exact ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩

theorem printfCore_b118_deadJump :
    DeadJumpOk (fun b' => printfCoreDeadTargetBool b' = true) code
      (Fn.printf_core.instrs_b118 place_printf_core) := by
  unfold Fn.printf_core.instrs_b118 Fn.printf_core.t_b118
  apply DeadJumpOk.of_condBr_keepRsp (i := 4) _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply jcc_lastPreservesRsp (len := 6) (cc := 8) (off := BitVec.signExtend 64 (0x22a7 : BitVec 32))
  · intro blockCode
    exact engine_runsEffect_models (L := []) (code := code) (blockCode := blockCode)
      (ib := [0x0F, 0x88, 0xA7, 0x22, 0x00, 0x00])
      (fun _ => jcc_rel32_effect_step (place_printf_core.pc Fn.printf_core.code 390) 8 0x22a7)
      (fun _ => jcc_rel32_effect_exact (place_printf_core.pc Fn.printf_core.code 390) 8 0x22a7)
      (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩)
      (fun _ _ => by kernel_rfl) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  · intro s h _ _
    exact ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩

theorem printfCore_b554_deadJump :
    DeadJumpOk (fun b' => printfCoreDeadTargetBool b' = true) code
      (Fn.printf_core.instrs_b554 place_printf_core) := by
  unfold Fn.printf_core.instrs_b554 Fn.printf_core.t_b554
  apply DeadJumpOk.of_condBr_keepRsp (i := 4) _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply jcc_lastPreservesRsp (len := 6) (cc := 5) (off := BitVec.signExtend 64 (0x95 : BitVec 32))
  · intro blockCode
    exact engine_runsEffect_models (L := []) (code := code) (blockCode := blockCode)
      (ib := [0x0F, 0x85, 0x95, 0x00, 0x00, 0x00])
      (fun _ => jcc_rel32_effect_step (place_printf_core.pc Fn.printf_core.code 2109) 5 0x95)
      (fun _ => jcc_rel32_effect_exact (place_printf_core.pc Fn.printf_core.code 2109) 5 0x95)
      (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩)
      (fun _ _ => by kernel_rfl) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  · intro s h _ _
    exact ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩

theorem printfCore_b555_deadJump :
    DeadJumpOk (fun b' => printfCoreDeadTargetBool b' = true) code
      (Fn.printf_core.instrs_b555 place_printf_core) := by
  unfold Fn.printf_core.instrs_b555 Fn.printf_core.t_b555
  apply DeadJumpOk.of_condBr_keepRsp (i := 4) _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply jcc_lastPreservesRsp (len := 6) (cc := 4) (off := BitVec.signExtend 64 (0xffffdd42 : BitVec 32))
  · intro blockCode
    exact engine_runsEffect_models (L := []) (code := code) (blockCode := blockCode)
      (ib := [0x0F, 0x84, 0x42, 0xDD, 0xFF, 0xFF])
      (fun _ => jcc_rel32_effect_step (place_printf_core.pc Fn.printf_core.code 2112) 4 0xffffdd42)
      (fun _ => jcc_rel32_effect_exact (place_printf_core.pc Fn.printf_core.code 2112) 4 0xffffdd42)
      (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩)
      (fun _ _ => by kernel_rfl) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  · intro s h _ _
    exact ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩

theorem printfCore_b559_deadJump :
    DeadJumpOk (fun b' => printfCoreDeadTargetBool b' = true) code
      (Fn.printf_core.instrs_b559 place_printf_core) := by
  unfold Fn.printf_core.instrs_b559 Fn.printf_core.t_b559
  apply DeadJumpOk.of_condBr_keepRsp (i := 4) _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply jcc_lastPreservesRsp (len := 2) (cc := 5) (off := BitVec.signExtend 64 (0xd7 : BitVec 8))
  · intro blockCode
    exact engine_runsEffect_models (L := []) (code := code) (blockCode := blockCode)
      (ib := [0x75, 0xD7])
      (fun _ => jcc_rel8_effect_step (place_printf_core.pc Fn.printf_core.code 2125) 5 0xd7)
      (fun _ => jcc_rel8_effect_exact (place_printf_core.pc Fn.printf_core.code 2125) 5 0xd7)
      (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩)
      (fun _ _ => by kernel_rfl) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  · intro s h _ _
    exact ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩

theorem printfCore_b562_deadJump :
    DeadJumpOk (fun b' => printfCoreDeadTargetBool b' = true) code
      (Fn.printf_core.instrs_b562 place_printf_core) := by
  unfold Fn.printf_core.instrs_b562 Fn.printf_core.t_b562
  apply DeadJumpOk.of_condBr_keepRsp (i := 4) _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply jcc_lastPreservesRsp (len := 2) (cc := 4) (off := BitVec.signExtend 64 (0xd3 : BitVec 8))
  · intro blockCode
    exact engine_runsEffect_models (L := []) (code := code) (blockCode := blockCode)
      (ib := [0x74, 0xD3])
      (fun _ => jcc_rel8_effect_step (place_printf_core.pc Fn.printf_core.code 2130) 4 0xd3)
      (fun _ => jcc_rel8_effect_exact (place_printf_core.pc Fn.printf_core.code 2130) 4 0xd3)
      (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩)
      (fun _ _ => by kernel_rfl) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  · intro s h _ _
    exact ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩

/-! ## 3. `EpilogueFpBlock` certificate for `b567` (`lea -0x28(%rbp), %rsp`) -/

private theorem b567_step0 :
    EpilogueFpStep (entryMap (Fn.printf_core.live 567))
      rmap%[(1, 1), (2, 2), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]
      (Fn.printf_core.o_b567_0 place_printf_core) 40 := by
  refine ⟨5, 55, by decide +kernel, by decide +kernel, ?_⟩
  intro cm v w k u ran _ _
  unfold Fn.printf_core.o_b567_0 at ran
  obtain ⟨_, hw⟩ := first_output (dialect cm) (OpOn.eval_out_kernel ..) ran
  rw [hw]
  simp only [EffectPart.value, leaR64Effect, AddrMode.addr, AddrMode.reg64, Disp.value,
    writtenValue, List.findSome?, Reg.ofWrite?, ↓reduceIte, Option.getD_some,
    Value.get_mk, cfg_eval, stateOf, Reg.write, Operand.read_reg64, Operand.write_reg64,
    gprIndex]
  have h5 : (BitVec.setWidth 5 (5 : BitVec 4)).toNat = 5 := rfl
  simp only [h5, Fin.getElem_fin, Vector.getElem_set_self]
  change v[5].get 64 + BitVec.signExtend 64 216#8 = v[5].get 64 - 40#64
  rw [show BitVec.signExtend 64 216#8 = -40#64 by decide]
  bv_omega

theorem printfCore_b567_epilogue {isDeadTarget : Nat → Prop} :
    EpilogueFpBlock chatMaxDepth chatDepth chatMember isDeadTarget "printf_core" 567 code 8 40
      (Fn.printf_core.instrs_b567 place_printf_core) := by
  unfold Fn.printf_core.instrs_b567
  refine EpilogueFpBlock.mk (ds := [48, 48, 40, 32, 24, 16, 8, 0])
    (by decide) b567_step0 ?_ rfl (short_list_ext (by decide +kernel)) ?_ ?_
  · chat_fast_depths
  · chat_return_edge 75 Fn.printf_core.t_b567 place_printf_core slots 78
  · intro _ _ _ _ _ _ _ _ _ _ heval _ _
    exact nomatch bodyNoLocalIn_sound (bad := fun _ => true) (by kernel_rfl) heval

/-! ## 4. RBP liveness and `ThreadAt` discharge at `b567` -/

/-- At `b567` entry (`index = 0`), RBP (register 5) is live in `entryMap (live 567)`. -/
theorem printfCore_b567_rbp_live : (5, 5) ∈ entryMap (Fn.printf_core.live 567) := by
  decide +kernel

/-- Discharge `rbp s = base - 8#64` directly at a `ThreadAt` boundary of
    `printf_core` block `567` (`index = 0`) whenever `base = B + 328#64` and
    `scope[5].get 64 = B + 320#64`. -/
theorem printfCore_rbp_of_threadAt {B base : BitVec 64} {root : Nat}
    {t : Thread KernelData} {s : KernelState}
    (sp : base = B + 328#64)
    (atB567 : ThreadAt instrs root t s)
    (hfn : t.fn = "printf_core") (hlbl : t.label = 567) (hidx : t.index = 0)
    (bp : ∀ (h5 : 5 < t.cursor.size), t.cursor.scope[5].get 64 = B + 320#64) :
    rbp s = base - BitVec.ofNat 64 8 := by
  have entryFound : image.entry "printf_core" = some ⟨Fn.printf_core.fn, place_printf_core⟩ :=
    Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.printf_core.fn, place_printf_core⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == "printf_core")) rfl
  obtain ⟨e, found, ⟨body, hbody⟩, is, _, hdrop, _, _, _, _, atRegs, _⟩ := atB567
  rw [hfn] at found
  obtain rfl := Option.some.inj (entryFound.symm.trans found)
  rw [hlbl, hidx, InstrsOn.drop_zero] at hdrop
  rw [hlbl] at hbody
  have hmap1 : is.map = ((instrs.fn t.fn ⟨Fn.printf_core.fn, place_printf_core⟩ (hfn ▸ entryFound)).instrs 567).map := by
    have hEq := congrArg (fun p : Σ n, InstrsOn KernelData Target Target.sig n => p.2.map) hdrop
    exact hEq.symm
  have hmap2 := ((instrs.fn t.fn ⟨Fn.printf_core.fn, place_printf_core⟩ (hfn ▸ entryFound)).block 567 body hbody).entry
  have hmem : (5, 5) ∈ is.map := by
    rw [hmap1, hmap2]
    exact printfCore_b567_rbp_live
  obtain ⟨h5, eqBp⟩ := atRegs 5 5 hmem
  have hrbp : rbp s = t.cursor.scope[5].get 64 := by rw [eqBp]; rfl
  rw [hrbp, bp h5, sp]
  bv_omega

end ProvableZdr.Llama2c.Certificates.ChatCode.PrintfCoreClosure
