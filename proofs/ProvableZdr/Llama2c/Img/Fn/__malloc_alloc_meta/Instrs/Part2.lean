/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.__malloc_alloc_meta
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.__malloc_alloc_meta

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_4885C0 (p : BitVec 64) :
    EngineSpec p [0x48, 0x85, 0xC0] (fun s => s.RIP = p) (testR64R64Effect p 0 0)
      [.gpr 0, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x85, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step p 0x48 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact p 0x48 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR64R64Effect_footprint p 0 0).facts pre_rip)

private theorem spec_4889C5 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xC5] (fun s => s.RIP = p) (movR64R64Effect p 5 0)
      [.gpr 0] [] [.reg 5, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xC5]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 5 0).facts pre_rip)

private theorem spec_4D85E4 (p : BitVec 64) :
    EngineSpec p [0x4D, 0x85, 0xE4] (fun s => s.RIP = p) (testR64R64Effect p 12 12)
      [.gpr 12, .gpr 12] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x85, 0xE4]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step p 0x4d 0xe4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact p 0x4d 0xe4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR64R64Effect_footprint p 12 12).facts pre_rip)

private theorem spec_4531C9 (p : BitVec 64) :
    EngineSpec p [0x45, 0x31, 0xC9] (fun s => s.RIP = p) (xorR32R32Effect p 3 9 9)
      [] [] [.reg 9, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step p 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact p 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 3 9).facts pre_rip)

private theorem spec_31D2 (p : BitVec 64) :
    EngineSpec p [0x31, 0xD2] (fun s => s.RIP = p) (xorR32R32Effect p 2 2 2)
      [] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xD2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 2).facts pre_rip)

private theorem spec_41B8FFFFFFFF (p : BitVec 64) :
    EngineSpec p [0x41, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF] (fun s => s.RIP = p) (movR32Imm32Effect p 6 8 0xffffffff)
      [] [] [.reg 8, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step p 0x41 0xb8 (by kernel_decide) (by kernel_decide) 0xffffffff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact p 0x41 0xb8 (by kernel_decide) (by kernel_decide) 0xffffffff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 6 8 0xffffffff).facts pre_rip)

private theorem spec_4883F8FF (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xF8, 0xFF] (fun s => s.RIP = p) (cmpR64Imm8Effect p 0 0xff)
      [.gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xF8, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step p 0x48 0xf8 0xff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact p 0x48 0xf8 0xff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64Imm8Effect_footprint p 0 0xff).facts pre_rip)

private theorem spec_F7C5FF0F0000 (p : BitVec 64) :
    EngineSpec p [0xF7, 0xC5, 0xFF, 0x0F, 0x00, 0x00] (fun s => s.RIP = p) (testR32Imm32Effect p 6 5 0xfff)
      [.gpr 5] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF7, 0xC5, 0xFF, 0x0F, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_imm32_effect_step p 0xc5 0xfff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_imm32_effect_exact p 0xc5 0xfff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32Imm32Effect_footprint p 6 5 0xfff).facts pre_rip)

private theorem spec_4889D0 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xD0] (fun s => s.RIP = p) (movR64R64Effect p 0 2)
      [.gpr 2] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xD0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 0 2).facts pre_rip)

private theorem spec_4889EF (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xEF] (fun s => s.RIP = p) (movR64R64Effect p 7 5)
      [.gpr 5] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xEF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 5).facts pre_rip)

private theorem spec_BE00100000 (p : BitVec 64) :
    EngineSpec p [0xBE, 0x00, 0x10, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 6 0x1000)
      [] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBE, 0x00, 0x10, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xbe (by kernel_decide) 0x1000) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xbe (by kernel_decide) 0x1000) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 6 0x1000).facts pre_rip)

noncomputable def o_b22_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 80) (testR64R64Effect (π.pc code 80) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (testR64R64Effect (π.pc code 80) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.nil))

theorem instr_b22_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 22)) (place___malloc_alloc_meta.pc code 80)
      [0x48, 0x85, 0xC0] (o_b22_0 place___malloc_alloc_meta)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 81) := by
  have f0 := (spec_4885C0 (place___malloc_alloc_meta.pc code 80)).facts
  have r0 := (spec_4885C0 (place___malloc_alloc_meta.pc code 80)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 81) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b22 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 34, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 23, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b22 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 81)
      [0x0F, 0x84, 0xFD, 0x00, 0x00, 0x00] (t_b22 place___malloc_alloc_meta) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xFD, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___malloc_alloc_meta.pc code 81) 4 0xfd))
    (fun _ => (jcc_rel32_effect_exact (place___malloc_alloc_meta.pc code 81) 4 0xfd))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___malloc_alloc_meta.blockAddr code 34) (fall := place___malloc_alloc_meta.blockAddr code 23) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b23_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 82) (leaR64Effect (π.pc code 82) 7 (.base 0 (.d32 0x1000))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (leaR64Effect (π.pc code 82) 7 (.base 0 (.d32 0x1000))) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b23_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 23)) (place___malloc_alloc_meta.pc code 82)
      [0x48, 0x8D, 0xB8, 0x00, 0x10, 0x00, 0x00] (o_b23_0 place___malloc_alloc_meta)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 83) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 82) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 82)) (leaR64Effect (place___malloc_alloc_meta.pc code 82) 7 (.base 0 (.d32 0x1000)))
      [.gpr 0] [] [.reg 7, .rip] :=
    ((leaR64Effect_footprint (place___malloc_alloc_meta.pc code 82) 7 (.base 0 (.d32 0x1000))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0xB8, 0x00, 0x10, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___malloc_alloc_meta.pc code 82) 0x48 (by kernel_decide) 7 (.base 0 (.d32 0x1000)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___malloc_alloc_meta.pc code 82) 0x48 (by kernel_decide) 7 (.base 0 (.d32 0x1000)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 83) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b23 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 83) (movR32Imm32Effect (π.pc code 83) 5 0 0xc) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (movR32Imm32Effect (π.pc code 83) 5 0 0xc) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 24, RegMap.args [(0, 57), (2, 2), (3, 3), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))

theorem last_b23 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 83)
      [0xB8, 0x0C, 0x00, 0x00, 0x00] (t_b23 place___malloc_alloc_meta) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 83) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 83)) (movR32Imm32Effect (place___malloc_alloc_meta.pc code 83) 5 0 0xc)
      [] [] [.reg 0, .rip] :=
    ((movR32Imm32Effect_footprint (place___malloc_alloc_meta.pc code 83) 5 0 0xc).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0x0C, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place___malloc_alloc_meta.pc code 83) 0xb8 (by kernel_decide) 0xc) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place___malloc_alloc_meta.pc code 83) 0xb8 (by kernel_decide) 0xc) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___malloc_alloc_meta.pc code 84)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 59) (by kernel_rfl) (by kernel_decide))

noncomputable def t_b24 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 24)) 55⟩ { target := .local 25, kept := #v[], arity := rfl, guard := none })

noncomputable def o_b25_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 85) (movR64R64Effect (π.pc code 85) 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (movR64R64Effect (π.pc code 85) 5 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b25_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 25)) (place___malloc_alloc_meta.pc code 85)
      [0x48, 0x89, 0xC5] (o_b25_0 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 86) := by
  have f0 := (spec_4889C5 (place___malloc_alloc_meta.pc code 85)).facts
  have r0 := (spec_4889C5 (place___malloc_alloc_meta.pc code 85)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 86) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b25_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 86) (cmpR64R64Effect (π.pc code 86) 7 0) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 0] []) (.flag .ZF)) #v[7, 0]
    (.letOp (n := 58) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (cmpR64R64Effect (π.pc code 86) 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 0]
    (.nil))

theorem instr_b25_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 86)
      [0x48, 0x39, 0xC7] (o_b25_1 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 87) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 86) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 86)) (cmpR64R64Effect (place___malloc_alloc_meta.pc code 86) 7 0)
      [.gpr 7, .gpr 0] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place___malloc_alloc_meta.pc code 86) 7 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0xC7]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place___malloc_alloc_meta.pc code 86) 0x48 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place___malloc_alloc_meta.pc code 86) 0x48 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 87) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b25 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 40, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b25 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 87)
      [0x0F, 0x84, 0x3F, 0x01, 0x00, 0x00] (t_b25 place___malloc_alloc_meta) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x3F, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___malloc_alloc_meta.pc code 87) 4 0x13f))
    (fun _ => (jcc_rel32_effect_exact (place___malloc_alloc_meta.pc code 87) 4 0x13f))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___malloc_alloc_meta.blockAddr code 40) (fall := place___malloc_alloc_meta.blockAddr code 26) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b26_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 88) (movR64M64Effect (π.pc code 88) 12 (.rip (π.rel32 code 17))) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 88) (ForAllInputs (DataLoadPre (π.pc code 88) (fun s => AddrMode.addr (.rip (π.rel32 code 17)) s ((π.pc code 88) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 88) 12 (.rip (π.rel32 code 17))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b26_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 26)) (place___malloc_alloc_meta.pc code 88)
      [0x4C, 0x8B, 0x25, 0xC2, 0x08, 0x01, 0x00] (o_b26_0 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 89) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 88) (ForAllInputs (DataLoadPre (place___malloc_alloc_meta.pc code 88) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 17)) s ((place___malloc_alloc_meta.pc code 88) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place___malloc_alloc_meta.pc code 88) 12 (.rip (place___malloc_alloc_meta.rel32 code 17)))
      [] [] [.reg 12, .rip] :=
    ((movR64M64Effect_footprint (place___malloc_alloc_meta.pc code 88) 12 (.rip (place___malloc_alloc_meta.rel32 code 17))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x25, 0xC2, 0x08, 0x01, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___malloc_alloc_meta.pc code 88) 0x4c (by kernel_decide) 4 (.rip (place___malloc_alloc_meta.rel32 code 17)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___malloc_alloc_meta.pc code 88) 0x4c (by kernel_decide) 4 (.rip (place___malloc_alloc_meta.rel32 code 17)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 89) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b26_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 89) (ForAllInputs (DataStorePre (π.pc code 89) (fun s => AddrMode.addr (.rip (π.rel32 code 18)) s ((π.pc code 89) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 89) (.rip (π.rel32 code 18)) 0xffffffff) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b26_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 89)
      [0x48, 0xC7, 0x05, 0x27, 0x0C, 0x01, 0x00, 0xFF, 0xFF, 0xFF, 0xFF] (o_b26_1 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 90) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 89) (ForAllInputs (DataStorePre (place___malloc_alloc_meta.pc code 89) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 18)) s ((place___malloc_alloc_meta.pc code 89) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (place___malloc_alloc_meta.pc code 89) (.rip (place___malloc_alloc_meta.rel32 code 18)) 0xffffffff)
      [] [] [.rip] :=
    ((movM64Imm32Effect_footprint (place___malloc_alloc_meta.pc code 89) (.rip (place___malloc_alloc_meta.rel32 code 18)) 0xffffffff).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC7, 0x05, 0x27, 0x0C, 0x01, 0x00, 0xFF, 0xFF, 0xFF, 0xFF]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data (place___malloc_alloc_meta.pc code 89) 0x48 (by kernel_decide) (.rip (place___malloc_alloc_meta.rel32 code 18)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data (place___malloc_alloc_meta.pc code 89) 0x48 (by kernel_decide) (.rip (place___malloc_alloc_meta.rel32 code 18)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 90) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b26_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 90) (testR64R64Effect (π.pc code 90) 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 59) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (testR64R64Effect (π.pc code 90) 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[55, 55]
    (.nil))

theorem instr_b26_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 90)
      [0x4D, 0x85, 0xE4] (o_b26_2 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 91) := by
  have f2 := (spec_4D85E4 (place___malloc_alloc_meta.pc code 90)).facts
  have r2 := (spec_4D85E4 (place___malloc_alloc_meta.pc code 90)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 91) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b26 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.pure (condOp 5)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩))

theorem last_b26 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 91)
      [0x0F, 0x85, 0x74, 0xFF, 0xFF, 0xFF] (t_b26 place___malloc_alloc_meta) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x74, 0xFF, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___malloc_alloc_meta.pc code 91) 5 0xffffff74))
    (fun _ => (jcc_rel32_effect_exact (place___malloc_alloc_meta.pc code 91) 5 0xffffff74))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 60) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___malloc_alloc_meta.blockAddr code 17) (fall := place___malloc_alloc_meta.blockAddr code 27) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b27_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 92) (movR64M64Effect (π.pc code 92) 1 (.rip (π.rel32 code 19))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 92) (ForAllInputs (DataLoadPre (π.pc code 92) (fun s => AddrMode.addr (.rip (π.rel32 code 19)) s ((π.pc code 92) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 92) 1 (.rip (π.rel32 code 19))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b27_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 27)) (place___malloc_alloc_meta.pc code 92)
      [0x48, 0x8B, 0x0D, 0xAF, 0x08, 0x01, 0x00] (o_b27_0 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 93) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 92) (ForAllInputs (DataLoadPre (place___malloc_alloc_meta.pc code 92) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 19)) s ((place___malloc_alloc_meta.pc code 92) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place___malloc_alloc_meta.pc code 92) 1 (.rip (place___malloc_alloc_meta.rel32 code 19)))
      [] [] [.reg 1, .rip] :=
    ((movR64M64Effect_footprint (place___malloc_alloc_meta.pc code 92) 1 (.rip (place___malloc_alloc_meta.rel32 code 19))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x0D, 0xAF, 0x08, 0x01, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___malloc_alloc_meta.pc code 92) 0x48 (by kernel_decide) 1 (.rip (place___malloc_alloc_meta.rel32 code 19)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___malloc_alloc_meta.pc code 92) 0x48 (by kernel_decide) 1 (.rip (place___malloc_alloc_meta.rel32 code 19)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 93) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b27_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 93) (xorR32R32Effect (π.pc code 93) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (xorR32R32Effect (π.pc code 93) 3 9 9) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b27_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 93)
      [0x45, 0x31, 0xC9] (o_b27_1 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (9, 57), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 94) := by
  have f1 := (spec_4531C9 (place___malloc_alloc_meta.pc code 93)).facts
  have r1 := (spec_4531C9 (place___malloc_alloc_meta.pc code 93)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (9, 57), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 94) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b27_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 94) (xorR32R32Effect (π.pc code 94) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (xorR32R32Effect (π.pc code 94) 2 2 2) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b27_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (9, 57), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 94)
      [0x31, 0xD2] (o_b27_2 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 57), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 95) := by
  have f2 := (spec_31D2 (place___malloc_alloc_meta.pc code 94)).facts
  have r2 := (spec_31D2 (place___malloc_alloc_meta.pc code 94)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 57), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 95) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b27_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 95) (xorR32R32Effect (π.pc code 95) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (xorR32R32Effect (π.pc code 95) 2 7 7) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b27_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 57), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 95)
      [0x31, 0xFF] (o_b27_3 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (7, 61), (9, 57), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 96) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 95) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 95)) (xorR32R32Effect (place___malloc_alloc_meta.pc code 95) 2 7 7)
      [] [] [.reg 7, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place___malloc_alloc_meta.pc code 95) 2 7).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xFF]) f3
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step (place___malloc_alloc_meta.pc code 95) 0xff (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact (place___malloc_alloc_meta.pc code 95) 0xff (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (7, 61), (9, 57), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 96) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b27_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 96) (movR32Imm32Effect (π.pc code 96) 6 12 0x2) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (movR32Imm32Effect (π.pc code 96) 6 12 0x2) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b27_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (7, 61), (9, 57), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 96)
      [0x41, 0xBC, 0x02, 0x00, 0x00, 0x00] (o_b27_4 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (7, 61), (9, 57), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 97) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 96) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 96)) (movR32Imm32Effect (place___malloc_alloc_meta.pc code 96) 6 12 0x2)
      [] [] [.reg 12, .rip] :=
    ((movR32Imm32Effect_footprint (place___malloc_alloc_meta.pc code 96) 6 12 0x2).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xBC, 0x02, 0x00, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step (place___malloc_alloc_meta.pc code 96) 0x41 0xbc (by kernel_decide) (by kernel_decide) 0x2) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact (place___malloc_alloc_meta.pc code 96) 0x41 0xbc (by kernel_decide) (by kernel_decide) 0x2) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (7, 61), (9, 57), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 97) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b27_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 97) (movR32Imm32Effect (π.pc code 97) 6 8 0xffffffff) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (movR32Imm32Effect (π.pc code 97) 6 8 0xffffffff) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b27_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (7, 61), (9, 57), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 97)
      [0x41, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF] (o_b27_5 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 98) := by
  have f5 := (spec_41B8FFFFFFFF (place___malloc_alloc_meta.pc code 97)).facts
  have r5 := (spec_41B8FFFFFFFF (place___malloc_alloc_meta.pc code 97)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 98) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b27_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 98) (shlR64ClEffect (π.pc code 98) 3 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 12))) #v[63, 55]
    (.letOp (n := 68) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (shlR64ClEffect (π.pc code 98) 3 12) (Reg.operands [.gpr 12, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63, 55]
    (.nil))

theorem instr_b27_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 98)
      [0x49, 0xD3, 0xE4] (o_b27_6 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 99) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 98) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 98)) (shlR64ClEffect (place___malloc_alloc_meta.pc code 98) 3 12)
      [.gpr 12, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 12, .flags, .rip] :=
    ((shlR64ClEffect_footprint (place___malloc_alloc_meta.pc code 98) 3 12).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0xD3, 0xE4]) f6
    (fun tsc pf => (StepEffectAt.of_model (shl_r64_cl_effect_step (place___malloc_alloc_meta.pc code 98) 0x49 0xe4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r64_cl_effect_exact (place___malloc_alloc_meta.pc code 98) 0x49 0xe4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 99) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b27_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 99) (movR32Imm32Effect (π.pc code 99) 5 1 0x22) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (movR32Imm32Effect (π.pc code 99) 5 1 0x22) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b27_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 99)
      [0xB9, 0x22, 0x00, 0x00, 0x00] (o_b27_7 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 69), (2, 59), (3, 3), (4, 4), (5, 5), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 100) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 99) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 99)) (movR32Imm32Effect (place___malloc_alloc_meta.pc code 99) 5 1 0x22)
      [] [] [.reg 1, .rip] :=
    ((movR32Imm32Effect_footprint (place___malloc_alloc_meta.pc code 99) 5 1 0x22).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB9, 0x22, 0x00, 0x00, 0x00]) f7
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place___malloc_alloc_meta.pc code 99) 0xb9 (by kernel_decide) 0x22) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place___malloc_alloc_meta.pc code 99) 0xb9 (by kernel_decide) 0x22) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 69), (2, 59), (3, 3), (4, 4), (5, 5), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 100) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b27_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 100) (movR64R64Effect (π.pc code 100) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[67]
    (.letOp (n := 72) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (movR64R64Effect (π.pc code 100) 6 12) (Reg.operands [.gpr 12] [])) #v[67]
    (.nil))

theorem instr_b27_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 69), (2, 59), (3, 3), (4, 4), (5, 5), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 100)
      [0x4C, 0x89, 0xE6] (o_b27_8 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 69), (2, 59), (3, 3), (4, 4), (5, 5), (6, 71), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 101) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 100) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 100)) (movR64R64Effect (place___malloc_alloc_meta.pc code 100) 6 12)
      [.gpr 12] [] [.reg 6, .rip] :=
    ((movR64R64Effect_footprint (place___malloc_alloc_meta.pc code 100) 6 12).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xE6]) f8
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___malloc_alloc_meta.pc code 100) 0x4c 0xe6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___malloc_alloc_meta.pc code 100) 0x4c 0xe6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 69), (2, 59), (3, 3), (4, 4), (5, 5), (6, 71), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 101) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b27_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 101) (shlR64Effect (π.pc code 101) 4 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (shlR64Effect (π.pc code 101) 4 6 12) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[71]
    (.nil))

theorem instr_b27_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 69), (2, 59), (3, 3), (4, 4), (5, 5), (6, 71), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 101)
      [0x48, 0xC1, 0xE6, 0x0C] (o_b27_9 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 69), (2, 59), (3, 3), (4, 4), (5, 5), (6, 73), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 102) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 101) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 101)) (shlR64Effect (place___malloc_alloc_meta.pc code 101) 4 6 12)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    ((shlR64Effect_footprint (place___malloc_alloc_meta.pc code 101) 4 6 12).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC1, 0xE6, 0x0C]) f9
    (fun tsc pf => (StepEffectAt.of_model (shl_r64_imm8_effect_step (place___malloc_alloc_meta.pc code 101) 0x48 0xe6 0xc (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r64_imm8_effect_exact (place___malloc_alloc_meta.pc code 101) 0x48 0xe6 0xc (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 0), (1, 69), (2, 59), (3, 3), (4, 4), (5, 5), (6, 73), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 102) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b27 (π : Placement) : Body LinuxUser.KernelData 75 :=
  .letOp (n := 75) (.out (π.pc code 102) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 103)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 76) (.exec (π.pc code 102) (ForAllInputs (DataPushPre (π.pc code 102))) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 103)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 77) (.const ⟨64, π.pc code 103⟩) #v[]
    (.terminate (.call ⟨.fn "__mmap", RegMap.args [(0, 0), (1, 69), (2, 59), (3, 3), (4, 75), (5, 5), (6, 73), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ { target := .local 28, kept := #v[], arity := rfl, guard := some (Fin.last 77) }))))

theorem last_b27 (cm blockCode : CodeMap) :
    InstrLast (n := 75) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(0, 0), (1, 69), (2, 59), (3, 3), (4, 4), (5, 5), (6, 73), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 102)
      [0xE8, 0x60, 0x17, 0x00, 0x00] (t_b27 place___malloc_alloc_meta) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 102) (ForAllInputs (DataPushPre (place___malloc_alloc_meta.pc code 102))) (callEffect (fun _ => (place___malloc_alloc_meta.sym "__mmap")) (place___malloc_alloc_meta.pc code 103))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___malloc_alloc_meta.pc code 102) (place___malloc_alloc_meta.sym "__mmap") (place___malloc_alloc_meta.pc code 103)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x60, 0x17, 0x00, 0x00]) f10
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___malloc_alloc_meta.pc code 102) 0x1760 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___malloc_alloc_meta.pc code 102) 0x1760 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 75) (InstrLastInside.out (n := 75) f10 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 76) (ρ' := rmap%[(0, 0), (1, 69), (2, 59), (3, 3), (4, 75), (5, 5), (6, 73), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.sym "__mmap") f10 r10 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 77) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b28_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 103) (cmpR64Imm8Effect (π.pc code 103) 0 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (cmpR64Imm8Effect (π.pc code 103) 0 0xff) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b28_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 28)) (place___malloc_alloc_meta.pc code 103)
      [0x48, 0x83, 0xF8, 0xFF] (o_b28_0 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 104) := by
  have f0 := (spec_4883F8FF (place___malloc_alloc_meta.pc code 103)).facts
  have r0 := (spec_4883F8FF (place___malloc_alloc_meta.pc code 103)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 104) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b28 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b28 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 104)
      [0x0F, 0x84, 0x7E, 0xFE, 0xFF, 0xFF] (t_b28 place___malloc_alloc_meta) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x7E, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___malloc_alloc_meta.pc code 104) 4 0xfffffe7e))
    (fun _ => (jcc_rel32_effect_exact (place___malloc_alloc_meta.pc code 104) 4 0xfffffe7e))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___malloc_alloc_meta.blockAddr code 5) (fall := place___malloc_alloc_meta.blockAddr code 29) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b29_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 105) (leaR64Effect (π.pc code 105) 5 (.base 0 (.d32 0x1000))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (leaR64Effect (π.pc code 105) 5 (.base 0 (.d32 0x1000))) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b29_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 29)) (place___malloc_alloc_meta.pc code 105)
      [0x48, 0x8D, 0xA8, 0x00, 0x10, 0x00, 0x00] (o_b29_0 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 106) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 105) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 105)) (leaR64Effect (place___malloc_alloc_meta.pc code 105) 5 (.base 0 (.d32 0x1000)))
      [.gpr 0] [] [.reg 5, .rip] :=
    ((leaR64Effect_footprint (place___malloc_alloc_meta.pc code 105) 5 (.base 0 (.d32 0x1000))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0xA8, 0x00, 0x10, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___malloc_alloc_meta.pc code 105) 0x48 (by kernel_decide) 5 (.base 0 (.d32 0x1000)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___malloc_alloc_meta.pc code 105) 0x48 (by kernel_decide) 5 (.base 0 (.d32 0x1000)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 106) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b29_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 106) (leaR64Effect (π.pc code 106) 0 (.sib 12 none 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (leaR64Effect (π.pc code 106) 0 (.sib 12 none 0 (.d8 0xff))) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b29_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 106)
      [0x49, 0x8D, 0x44, 0x24, 0xFF] (o_b29_1 place___malloc_alloc_meta)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 107) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 106) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 106)) (leaR64Effect (place___malloc_alloc_meta.pc code 106) 0 (.sib 12 none 0 (.d8 0xff)))
      [.gpr 12] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place___malloc_alloc_meta.pc code 106) 0 (.sib 12 none 0 (.d8 0xff))).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x8D, 0x44, 0x24, 0xFF]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___malloc_alloc_meta.pc code 106) 0x49 (by kernel_decide) 0 (.sib 12 none 0 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___malloc_alloc_meta.pc code 106) 0x49 (by kernel_decide) 0 (.sib 12 none 0 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 107) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b29_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 107) (ForAllInputs (DataRmwPre (π.pc code 107) (fun s => AddrMode.addr (.rip (π.rel32 code 21)) s ((π.pc code 107) + BitVec.ofNat 64 8)) 8)) (addMImm8Effect (π.pc code 107) 8 64 (.rip (π.rel32 code 21)) 0x1) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b29_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 107)
      [0x48, 0x83, 0x05, 0x6A, 0x08, 0x01, 0x00, 0x01] (o_b29_2 place___malloc_alloc_meta)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 108) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 107) (ForAllInputs (DataRmwPre (place___malloc_alloc_meta.pc code 107) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 21)) s ((place___malloc_alloc_meta.pc code 107) + BitVec.ofNat 64 8)) 8)) (addMImm8Effect (place___malloc_alloc_meta.pc code 107) 8 64 (.rip (place___malloc_alloc_meta.rel32 code 21)) 0x1)
      [] [] [.flags, .rip] :=
    ((addMImm8Effect64_footprint (place___malloc_alloc_meta.pc code 107) 8 (.rip (place___malloc_alloc_meta.rel32 code 21)) 0x1).facts (ForAllInputs.of_stateOf (DataRmwPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0x05, 0x6A, 0x08, 0x01, 0x00, 0x01]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (add_m64_imm8_effect_step_data (place___malloc_alloc_meta.pc code 107) 0x48 (by kernel_decide) (.rip (place___malloc_alloc_meta.rel32 code 21)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (add_m64_imm8_effect_exact_data (place___malloc_alloc_meta.pc code 107) 0x48 (by kernel_decide) (.rip (place___malloc_alloc_meta.rel32 code 21)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 108) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b29_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 108) (ForAllInputs (DataStorePre (π.pc code 108) (fun s => AddrMode.addr (.rip (π.rel32 code 22)) s ((π.pc code 108) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 108) 5 (.rip (π.rel32 code 22))) (Reg.operands [.gpr 5] [])) #v[55]
    (.nil)

theorem instr_b29_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 108)
      [0x48, 0x89, 0x2D, 0x7B, 0x08, 0x01, 0x00] (o_b29_3 place___malloc_alloc_meta)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 109) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 108) (ForAllInputs (DataStorePre (place___malloc_alloc_meta.pc code 108) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 22)) s ((place___malloc_alloc_meta.pc code 108) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___malloc_alloc_meta.pc code 108) 5 (.rip (place___malloc_alloc_meta.rel32 code 22)))
      [.gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place___malloc_alloc_meta.pc code 108) 5 (.rip (place___malloc_alloc_meta.rel32 code 22))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x2D, 0x7B, 0x08, 0x01, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___malloc_alloc_meta.pc code 108) 0x48 (by kernel_decide) 5 (.rip (place___malloc_alloc_meta.rel32 code 22)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___malloc_alloc_meta.pc code 108) 0x48 (by kernel_decide) 5 (.rip (place___malloc_alloc_meta.rel32 code 22)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 109) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b29_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 62 :=
  .letOp (n := 61) (.exec (π.pc code 109) (ForAllInputs (DataStorePre (π.pc code 109) (fun s => AddrMode.addr (.rip (π.rel32 code 23)) s ((π.pc code 109) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 109) 0 (.rip (π.rel32 code 23))) (Reg.operands [.gpr 0] [])) #v[57]
    (.nil)

theorem instr_b29_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 109)
      [0x48, 0x89, 0x05, 0x54, 0x08, 0x01, 0x00] (o_b29_4 place___malloc_alloc_meta)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 110) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 109) (ForAllInputs (DataStorePre (place___malloc_alloc_meta.pc code 109) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 23)) s ((place___malloc_alloc_meta.pc code 109) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___malloc_alloc_meta.pc code 109) 0 (.rip (place___malloc_alloc_meta.rel32 code 23)))
      [.gpr 0] [] [.rip] :=
    ((movM64R64Effect_footprint (place___malloc_alloc_meta.pc code 109) 0 (.rip (place___malloc_alloc_meta.rel32 code 23))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x05, 0x54, 0x08, 0x01, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___malloc_alloc_meta.pc code 109) 0x48 (by kernel_decide) 0 (.rip (place___malloc_alloc_meta.rel32 code 23)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___malloc_alloc_meta.pc code 109) 0x48 (by kernel_decide) 0 (.rip (place___malloc_alloc_meta.rel32 code 23)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 61) (InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 110) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b29_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 110) (testR32Imm32Effect (π.pc code 110) 6 5 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (testR32Imm32Effect (π.pc code 110) 6 5 0xfff) (Reg.operands [.gpr 5] [])) #v[55]
    (.nil))

theorem instr_b29_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 110)
      [0xF7, 0xC5, 0xFF, 0x0F, 0x00, 0x00] (o_b29_5 place___malloc_alloc_meta)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 111) := by
  have f5 := (spec_F7C5FF0F0000 (place___malloc_alloc_meta.pc code 110)).facts
  have r5 := (spec_F7C5FF0F0000 (place___malloc_alloc_meta.pc code 110)).run cm blockCode
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f5 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 111) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b29 (_π : Placement) : Body LinuxUser.KernelData 64 :=
  .letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 18, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 30, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩))

theorem last_b29 (cm blockCode : CodeMap) :
    InstrLast (n := 64) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 111)
      [0x0F, 0x84, 0x25, 0xFF, 0xFF, 0xFF] (t_b29 place___malloc_alloc_meta) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x25, 0xFF, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___malloc_alloc_meta.pc code 111) 4 0xffffff25))
    (fun _ => (jcc_rel32_effect_exact (place___malloc_alloc_meta.pc code 111) 4 0xffffff25))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 64) r6 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___malloc_alloc_meta.blockAddr code 18) (fall := place___malloc_alloc_meta.blockAddr code 30) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b30 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 112) (subR64Imm8Effect (π.pc code 112) 12 0x2) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (subR64Imm8Effect (π.pc code 112) 12 0x2) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 31, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

theorem last_b30 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) (entryMap (live 30)) (place___malloc_alloc_meta.pc code 112)
      [0x49, 0x83, 0xEC, 0x02] (t_b30 place___malloc_alloc_meta) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 112) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 112)) (subR64Imm8Effect (place___malloc_alloc_meta.pc code 112) 12 0x2)
      [.gpr 12] [] [.reg 12, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place___malloc_alloc_meta.pc code 112) 12 0x2).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x83, 0xEC, 0x02]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place___malloc_alloc_meta.pc code 112) 0x49 0xec 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place___malloc_alloc_meta.pc code 112) 0x49 0xec 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___malloc_alloc_meta.pc code 113)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b31_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 113) (leaR64Effect (π.pc code 113) 0 (.base 5 (.d32 0x1000))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (leaR64Effect (π.pc code 113) 0 (.base 5 (.d32 0x1000))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b31_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 31)) (place___malloc_alloc_meta.pc code 113)
      [0x48, 0x8D, 0x85, 0x00, 0x10, 0x00, 0x00] (o_b31_0 place___malloc_alloc_meta)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 114) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 113) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 113)) (leaR64Effect (place___malloc_alloc_meta.pc code 113) 0 (.base 5 (.d32 0x1000)))
      [.gpr 5] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place___malloc_alloc_meta.pc code 113) 0 (.base 5 (.d32 0x1000))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x85, 0x00, 0x10, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___malloc_alloc_meta.pc code 113) 0x48 (by kernel_decide) 0 (.base 5 (.d32 0x1000)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___malloc_alloc_meta.pc code 113) 0x48 (by kernel_decide) 0 (.base 5 (.d32 0x1000)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 114) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b31_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 114) (ForAllInputs (DataStorePre (π.pc code 114) (fun s => AddrMode.addr (.rip (π.rel32 code 24)) s ((π.pc code 114) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 114) 12 (.rip (π.rel32 code 24))) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil)

theorem instr_b31_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 114)
      [0x4C, 0x89, 0x25, 0x36, 0x08, 0x01, 0x00] (o_b31_1 place___malloc_alloc_meta)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 115) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 114) (ForAllInputs (DataStorePre (place___malloc_alloc_meta.pc code 114) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 24)) s ((place___malloc_alloc_meta.pc code 114) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___malloc_alloc_meta.pc code 114) 12 (.rip (place___malloc_alloc_meta.rel32 code 24)))
      [.gpr 12] [] [.rip] :=
    ((movM64R64Effect_footprint (place___malloc_alloc_meta.pc code 114) 12 (.rip (place___malloc_alloc_meta.rel32 code 24))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x25, 0x36, 0x08, 0x01, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___malloc_alloc_meta.pc code 114) 0x4c (by kernel_decide) 4 (.rip (place___malloc_alloc_meta.rel32 code 24)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___malloc_alloc_meta.pc code 114) 0x4c (by kernel_decide) 4 (.rip (place___malloc_alloc_meta.rel32 code 24)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 115) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b31_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 115) (ForAllInputs (DataStorePre (π.pc code 115) (fun s => AddrMode.addr (.rip (π.rel32 code 25)) s ((π.pc code 115) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 115) 0 (.rip (π.rel32 code 25))) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil)

theorem instr_b31_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 115)
      [0x48, 0x89, 0x05, 0x4F, 0x08, 0x01, 0x00] (o_b31_2 place___malloc_alloc_meta)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 116) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 115) (ForAllInputs (DataStorePre (place___malloc_alloc_meta.pc code 115) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 25)) s ((place___malloc_alloc_meta.pc code 115) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___malloc_alloc_meta.pc code 115) 0 (.rip (place___malloc_alloc_meta.rel32 code 25)))
      [.gpr 0] [] [.rip] :=
    ((movM64R64Effect_footprint (place___malloc_alloc_meta.pc code 115) 0 (.rip (place___malloc_alloc_meta.rel32 code 25))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x05, 0x4F, 0x08, 0x01, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___malloc_alloc_meta.pc code 115) 0x48 (by kernel_decide) 0 (.rip (place___malloc_alloc_meta.rel32 code 25)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___malloc_alloc_meta.pc code 115) 0x48 (by kernel_decide) 0 (.rip (place___malloc_alloc_meta.rel32 code 25)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 116) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b31_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 116) (movR64M64Effect (π.pc code 116) 0 (.rip (π.rel32 code 26))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 116) (ForAllInputs (DataLoadPre (π.pc code 116) (fun s => AddrMode.addr (.rip (π.rel32 code 26)) s ((π.pc code 116) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 116) 0 (.rip (π.rel32 code 26))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b31_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 116)
      [0x48, 0x8B, 0x05, 0x40, 0x08, 0x01, 0x00] (o_b31_3 place___malloc_alloc_meta)
      rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 117) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 116) (ForAllInputs (DataLoadPre (place___malloc_alloc_meta.pc code 116) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 26)) s ((place___malloc_alloc_meta.pc code 116) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place___malloc_alloc_meta.pc code 116) 0 (.rip (place___malloc_alloc_meta.rel32 code 26)))
      [] [] [.reg 0, .rip] :=
    ((movR64M64Effect_footprint (place___malloc_alloc_meta.pc code 116) 0 (.rip (place___malloc_alloc_meta.rel32 code 26))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x05, 0x40, 0x08, 0x01, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___malloc_alloc_meta.pc code 116) 0x48 (by kernel_decide) 0 (.rip (place___malloc_alloc_meta.rel32 code 26)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___malloc_alloc_meta.pc code 116) 0x48 (by kernel_decide) 0 (.rip (place___malloc_alloc_meta.rel32 code 26)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 117) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b31_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 117) (testR64R64Effect (π.pc code 117) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[59, 59]
    (.letOp (n := 62) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (testR64R64Effect (π.pc code 117) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[59, 59]
    (.nil))

theorem instr_b31_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 117)
      [0x48, 0x85, 0xC0] (o_b31_4 place___malloc_alloc_meta)
      rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 118) := by
  have f4 := (spec_4885C0 (place___malloc_alloc_meta.pc code 117)).facts
  have r4 := (spec_4885C0 (place___malloc_alloc_meta.pc code 117)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f4 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 118) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b31 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 44, RegMap.args [(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 32, RegMap.args [(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))

theorem last_b31 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 118)
      [0x0F, 0x84, 0xBB, 0x00, 0x00, 0x00] (t_b31 place___malloc_alloc_meta) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xBB, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___malloc_alloc_meta.pc code 118) 4 0xbb))
    (fun _ => (jcc_rel32_effect_exact (place___malloc_alloc_meta.pc code 118) 4 0xbb))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 63) r5 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___malloc_alloc_meta.blockAddr code 44) (fall := place___malloc_alloc_meta.blockAddr code 32) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b32 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.exec (π.pc code 119) (ForAllInputs (DataStorePre (π.pc code 119) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 119) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 119) 5 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 0]
    (.terminate (.br ⟨.local 33, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

theorem last_b32 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) (entryMap (live 32)) (place___malloc_alloc_meta.pc code 119)
      [0x48, 0x89, 0x68, 0x08] (t_b32 place___malloc_alloc_meta) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 119) (ForAllInputs (DataStorePre (place___malloc_alloc_meta.pc code 119) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((place___malloc_alloc_meta.pc code 119) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place___malloc_alloc_meta.pc code 119) 5 (.base 0 (.d8 0x8)))
      [.gpr 5, .gpr 0] [] [.rip] :=
    ((movM64R64Effect_footprint (place___malloc_alloc_meta.pc code 119) 5 (.base 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x68, 0x08]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___malloc_alloc_meta.pc code 119) 0x48 (by kernel_decide) 5 (.base 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___malloc_alloc_meta.pc code 119) 0x48 (by kernel_decide) 5 (.base 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 55) (InstrLastInside.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___malloc_alloc_meta.pc code 120)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 56) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b33_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 120) (movR64M64Effect (π.pc code 120) 0 (.rip (π.rel32 code 27))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 120) (ForAllInputs (DataLoadPre (π.pc code 120) (fun s => AddrMode.addr (.rip (π.rel32 code 27)) s ((π.pc code 120) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 120) 0 (.rip (π.rel32 code 27))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b33_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 33)) (place___malloc_alloc_meta.pc code 120)
      [0x48, 0x8B, 0x05, 0xEC, 0x07, 0x01, 0x00] (o_b33_0 place___malloc_alloc_meta)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 121) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 120) (ForAllInputs (DataLoadPre (place___malloc_alloc_meta.pc code 120) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 27)) s ((place___malloc_alloc_meta.pc code 120) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place___malloc_alloc_meta.pc code 120) 0 (.rip (place___malloc_alloc_meta.rel32 code 27)))
      [] [] [.reg 0, .rip] :=
    ((movR64M64Effect_footprint (place___malloc_alloc_meta.pc code 120) 0 (.rip (place___malloc_alloc_meta.rel32 code 27))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x05, 0xEC, 0x07, 0x01, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___malloc_alloc_meta.pc code 120) 0x48 (by kernel_decide) 0 (.rip (place___malloc_alloc_meta.rel32 code 27)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___malloc_alloc_meta.pc code 120) 0x48 (by kernel_decide) 0 (.rip (place___malloc_alloc_meta.rel32 code 27)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 121) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b33_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 121) (ForAllInputs (DataStorePre (π.pc code 121) (fun s => AddrMode.addr (.rip (π.rel32 code 28)) s ((π.pc code 121) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 121) 5 (.rip (π.rel32 code 28))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b33_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 121)
      [0x48, 0x89, 0x2D, 0x25, 0x08, 0x01, 0x00] (o_b33_1 place___malloc_alloc_meta)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 122) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 121) (ForAllInputs (DataStorePre (place___malloc_alloc_meta.pc code 121) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 28)) s ((place___malloc_alloc_meta.pc code 121) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___malloc_alloc_meta.pc code 121) 5 (.rip (place___malloc_alloc_meta.rel32 code 28)))
      [.gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place___malloc_alloc_meta.pc code 121) 5 (.rip (place___malloc_alloc_meta.rel32 code 28))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x2D, 0x25, 0x08, 0x01, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___malloc_alloc_meta.pc code 121) 0x48 (by kernel_decide) 5 (.rip (place___malloc_alloc_meta.rel32 code 28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___malloc_alloc_meta.pc code 121) 0x48 (by kernel_decide) 5 (.rip (place___malloc_alloc_meta.rel32 code 28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 122) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b33_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 122) (ForAllInputs (DataStorePre (π.pc code 122) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 122) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 122) 0 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[55, 5]
    (.nil)

theorem instr_b33_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 122)
      [0x48, 0x89, 0x45, 0x00] (o_b33_2 place___malloc_alloc_meta)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 123) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 122) (ForAllInputs (DataStorePre (place___malloc_alloc_meta.pc code 122) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((place___malloc_alloc_meta.pc code 122) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place___malloc_alloc_meta.pc code 122) 0 (.base 5 (.d8 0x0)))
      [.gpr 0, .gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place___malloc_alloc_meta.pc code 122) 0 (.base 5 (.d8 0x0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x45, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___malloc_alloc_meta.pc code 122) 0x48 (by kernel_decide) 0 (.base 5 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___malloc_alloc_meta.pc code 122) 0x48 (by kernel_decide) 0 (.base 5 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 123) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b33_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 123) (movR64M64Effect (π.pc code 123) 0 (.rip (π.rel32 code 29))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 123) (ForAllInputs (DataLoadPre (π.pc code 123) (fun s => AddrMode.addr (.rip (π.rel32 code 29)) s ((π.pc code 123) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 123) 0 (.rip (π.rel32 code 29))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b33_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 123)
      [0x48, 0x8B, 0x05, 0x1A, 0x08, 0x01, 0x00] (o_b33_3 place___malloc_alloc_meta)
      rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 124) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 123) (ForAllInputs (DataLoadPre (place___malloc_alloc_meta.pc code 123) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 29)) s ((place___malloc_alloc_meta.pc code 123) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place___malloc_alloc_meta.pc code 123) 0 (.rip (place___malloc_alloc_meta.rel32 code 29)))
      [] [] [.reg 0, .rip] :=
    ((movR64M64Effect_footprint (place___malloc_alloc_meta.pc code 123) 0 (.rip (place___malloc_alloc_meta.rel32 code 29))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x05, 0x1A, 0x08, 0x01, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___malloc_alloc_meta.pc code 123) 0x48 (by kernel_decide) 0 (.rip (place___malloc_alloc_meta.rel32 code 29)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___malloc_alloc_meta.pc code 123) 0x48 (by kernel_decide) 0 (.rip (place___malloc_alloc_meta.rel32 code 29)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 124) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b33_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 62 :=
  .letOp (n := 61) (.exec (π.pc code 124) (ForAllInputs (DataStorePre (π.pc code 124) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 124) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 124) 7 (.base 0 (.d8 0x10)) 0x65) (Reg.operands [.gpr 0] [])) #v[59]
    (.nil)

theorem instr_b33_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 124)
      [0xC7, 0x40, 0x10, 0x65, 0x00, 0x00, 0x00] (o_b33_4 place___malloc_alloc_meta)
      rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 125) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 124) (ForAllInputs (DataStorePre (place___malloc_alloc_meta.pc code 124) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((place___malloc_alloc_meta.pc code 124) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (place___malloc_alloc_meta.pc code 124) 7 (.base 0 (.d8 0x10)) 0x65)
      [.gpr 0] [] [.rip] :=
    ((movM32Imm32Effect_footprint (place___malloc_alloc_meta.pc code 124) 7 (.base 0 (.d8 0x10)) 0x65).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC7, 0x40, 0x10, 0x65, 0x00, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data (place___malloc_alloc_meta.pc code 124) (.base 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x65)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data (place___malloc_alloc_meta.pc code 124) (.base 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x65)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 61) (InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 125) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b33_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 125) (movR64M64Effect (π.pc code 125) 0 (.rip (π.rel32 code 30))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 63) (.exec (π.pc code 125) (ForAllInputs (DataLoadPre (π.pc code 125) (fun s => AddrMode.addr (.rip (π.rel32 code 30)) s ((π.pc code 125) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 125) 0 (.rip (π.rel32 code 30))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b33_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 125)
      [0x48, 0x8B, 0x05, 0x0C, 0x08, 0x01, 0x00] (o_b33_5 place___malloc_alloc_meta)
      rmap%[(0, 62), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 126) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 125) (ForAllInputs (DataLoadPre (place___malloc_alloc_meta.pc code 125) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 30)) s ((place___malloc_alloc_meta.pc code 125) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place___malloc_alloc_meta.pc code 125) 0 (.rip (place___malloc_alloc_meta.rel32 code 30)))
      [] [] [.reg 0, .rip] :=
    ((movR64M64Effect_footprint (place___malloc_alloc_meta.pc code 125) 0 (.rip (place___malloc_alloc_meta.rel32 code 30))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x05, 0x0C, 0x08, 0x01, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___malloc_alloc_meta.pc code 125) 0x48 (by kernel_decide) 0 (.rip (place___malloc_alloc_meta.rel32 code 30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___malloc_alloc_meta.pc code 125) 0x48 (by kernel_decide) 0 (.rip (place___malloc_alloc_meta.rel32 code 30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f5 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 62), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 126) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b33_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 126) (leaR64Effect (π.pc code 126) 3 (.base 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (leaR64Effect (π.pc code 126) 3 (.base 0 (.d8 0x18))) (Reg.operands [.gpr 0] [])) #v[62]
    (.nil))

theorem instr_b33_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 62), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 126)
      [0x48, 0x8D, 0x58, 0x18] (o_b33_6 place___malloc_alloc_meta)
      rmap%[(0, 62), (1, 1), (2, 2), (3, 64), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 127) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 126) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 126)) (leaR64Effect (place___malloc_alloc_meta.pc code 126) 3 (.base 0 (.d8 0x18)))
      [.gpr 0] [] [.reg 3, .rip] :=
    ((leaR64Effect_footprint (place___malloc_alloc_meta.pc code 126) 3 (.base 0 (.d8 0x18))).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x58, 0x18]) f6
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___malloc_alloc_meta.pc code 126) 0x48 (by kernel_decide) 3 (.base 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___malloc_alloc_meta.pc code 126) 0x48 (by kernel_decide) 3 (.base 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f6 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 62), (1, 1), (2, 2), (3, 64), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 127) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b33_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 68 :=
  .letOp (n := 66) (.out (π.pc code 127) (movR32Imm32Effect (π.pc code 127) 5 0 0x64) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 67) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (movR32Imm32Effect (π.pc code 127) 5 0 0x64) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b33_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 62), (1, 1), (2, 2), (3, 64), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 127)
      [0xB8, 0x64, 0x00, 0x00, 0x00] (o_b33_7 place___malloc_alloc_meta)
      rmap%[(0, 66), (1, 1), (2, 2), (3, 64), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 128) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 127) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 127)) (movR32Imm32Effect (place___malloc_alloc_meta.pc code 127) 5 0 0x64)
      [] [] [.reg 0, .rip] :=
    ((movR32Imm32Effect_footprint (place___malloc_alloc_meta.pc code 127) 5 0 0x64).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0x64, 0x00, 0x00, 0x00]) f7
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place___malloc_alloc_meta.pc code 127) 0xb8 (by kernel_decide) 0x64) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place___malloc_alloc_meta.pc code 127) 0xb8 (by kernel_decide) 0x64) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f7 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 66), (1, 1), (2, 2), (3, 64), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 128) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b33 (_π : Placement) : Body LinuxUser.KernelData 68 :=
  .terminate (.br ⟨.local 15, RegMap.args [(0, 66), (1, 1), (2, 2), (3, 64), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩)

theorem last_b33 (cm blockCode : CodeMap) :
    InstrLast (n := 68) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(0, 66), (1, 1), (2, 2), (3, 64), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 128)
      [0xE9, 0x82, 0xFE, 0xFF, 0xFF] (t_b33 place___malloc_alloc_meta) := by
  have r8 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x82, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___malloc_alloc_meta.pc code 128) 0xfffffe82 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___malloc_alloc_meta.pc code 128) 0xfffffe82 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 68) r8 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___malloc_alloc_meta.blockAddr code 15) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b34_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 129) (movR32Imm32Effect (π.pc code 129) 5 2 0xc) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 129) (fun s => s.RIP = (π.pc code 129)) (movR32Imm32Effect (π.pc code 129) 5 2 0xc) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b34_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 34)) (place___malloc_alloc_meta.pc code 129)
      [0xBA, 0x0C, 0x00, 0x00, 0x00] (o_b34_0 place___malloc_alloc_meta)
      rmap%[(2, 55), (3, 3), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 130) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 129) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 129)) (movR32Imm32Effect (place___malloc_alloc_meta.pc code 129) 5 2 0xc)
      [] [] [.reg 2, .rip] :=
    ((movR32Imm32Effect_footprint (place___malloc_alloc_meta.pc code 129) 5 2 0xc).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBA, 0x0C, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place___malloc_alloc_meta.pc code 129) 0xba (by kernel_decide) 0xc) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place___malloc_alloc_meta.pc code 129) 0xba (by kernel_decide) 0xc) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(2, 55), (3, 3), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 130) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b34_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 130) (movR64R64Effect (π.pc code 130) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (movR64R64Effect (π.pc code 130) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b34_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(2, 55), (3, 3), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 130)
      [0x4C, 0x89, 0xE7] (o_b34_1 place___malloc_alloc_meta)
      rmap%[(2, 55), (3, 3), (4, 4), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 131) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 130) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 130)) (movR64R64Effect (place___malloc_alloc_meta.pc code 130) 7 12)
      [.gpr 12] [] [.reg 7, .rip] :=
    ((movR64R64Effect_footprint (place___malloc_alloc_meta.pc code 130) 7 12).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xE7]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___malloc_alloc_meta.pc code 130) 0x4c 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___malloc_alloc_meta.pc code 130) 0x4c 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(2, 55), (3, 3), (4, 4), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 131) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b34 (π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.out (π.pc code 131) (movR64R64Effect (π.pc code 131) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (movR64R64Effect (π.pc code 131) 0 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.terminate (.br ⟨.local 35, RegMap.args [(0, 59), (2, 55), (3, 3), (4, 4), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))

theorem last_b34 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(2, 55), (3, 3), (4, 4), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 131)
      [0x48, 0x89, 0xD0] (t_b34 place___malloc_alloc_meta) := by
  have f2 := (spec_4889D0 (place___malloc_alloc_meta.pc code 131)).facts
  have r2 := (spec_4889D0 (place___malloc_alloc_meta.pc code 131)).run cm blockCode
  refine InstrLast.ofInside (n := 59) (InstrLastInside.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 60) (ρ' := rmap%[(0, 59), (2, 55), (3, 3), (4, 4), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___malloc_alloc_meta.pc code 132)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 61) (by kernel_rfl) (by kernel_decide))

noncomputable def t_b35 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 35)) 55⟩ { target := .local 36, kept := #v[], arity := rfl, guard := none })

noncomputable def o_b36_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 133) (movR64R64Effect (π.pc code 133) 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (movR64R64Effect (π.pc code 133) 5 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b36_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 36)) (place___malloc_alloc_meta.pc code 133)
      [0x48, 0x89, 0xC5] (o_b36_0 place___malloc_alloc_meta)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 134) := by
  have f0 := (spec_4889C5 (place___malloc_alloc_meta.pc code 133)).facts
  have r0 := (spec_4889C5 (place___malloc_alloc_meta.pc code 133)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 134) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 134) (negR64Effect (π.pc code 134) 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (negR64Effect (π.pc code 134) 5) (Reg.operands [.gpr 5] [])) #v[55]
    (.nil))

theorem instr_b36_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 134)
      [0x48, 0xF7, 0xDD] (o_b36_1 place___malloc_alloc_meta)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 135) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 134) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 134)) (negR64Effect (place___malloc_alloc_meta.pc code 134) 5)
      [.gpr 5] [] [.reg 5, .flags, .rip] :=
    ((negR64Effect_footprint (place___malloc_alloc_meta.pc code 134) 5).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xF7, 0xDD]) f1
    (fun tsc pf => (StepEffectAt.of_model (neg_r64_effect_step (place___malloc_alloc_meta.pc code 134) 0x48 0xdd (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (neg_r64_effect_exact (place___malloc_alloc_meta.pc code 134) 0x48 0xdd (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 135) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 135) (andR32Imm32Effect (π.pc code 135) 6 5 0xfff) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (andR32Imm32Effect (π.pc code 135) 6 5 0xfff) (Reg.operands [.gpr 5] [])) #v[57]
    (.nil))

theorem instr_b36_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 135)
      [0x81, 0xE5, 0xFF, 0x0F, 0x00, 0x00] (o_b36_2 place___malloc_alloc_meta)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 136) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 135) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 135)) (andR32Imm32Effect (place___malloc_alloc_meta.pc code 135) 6 5 0xfff)
      [.gpr 5] [] [.reg 5, .flags, .rip] :=
    ((andR32Imm32Effect_footprint (place___malloc_alloc_meta.pc code 135) 6 5 0xfff).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0xE5, 0xFF, 0x0F, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm32_effect_step (place___malloc_alloc_meta.pc code 135) 0xe5 0xfff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm32_effect_exact (place___malloc_alloc_meta.pc code 135) 0xe5 0xfff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 136) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 136) (addR64R64Effect (π.pc code 136) 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 0] []) (.reg (.gpr 5))) #v[59, 0]
    (.letOp (n := 62) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (addR64R64Effect (π.pc code 136) 5 0) (Reg.operands [.gpr 5, .gpr 0] [])) #v[59, 0]
    (.nil))

theorem instr_b36_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 136)
      [0x48, 0x01, 0xC5] (o_b36_3 place___malloc_alloc_meta)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 61), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 137) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 136) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 136)) (addR64R64Effect (place___malloc_alloc_meta.pc code 136) 5 0)
      [.gpr 5, .gpr 0] [] [.reg 5, .flags, .rip] :=
    ((addR64R64Effect_footprint (place___malloc_alloc_meta.pc code 136) 5 0).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x01, 0xC5]) f3
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step (place___malloc_alloc_meta.pc code 136) 0x48 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact (place___malloc_alloc_meta.pc code 136) 0x48 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 61), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 137) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 137) (movR64R64Effect (π.pc code 137) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 64) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (movR64R64Effect (π.pc code 137) 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b36_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 61), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 137)
      [0x48, 0x89, 0xD0] (o_b36_4 place___malloc_alloc_meta)
      rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (5, 61), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 138) := by
  have f4 := (spec_4889D0 (place___malloc_alloc_meta.pc code 137)).facts
  have r4 := (spec_4889D0 (place___malloc_alloc_meta.pc code 137)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (5, 61), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 138) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 138) (ForAllInputs (DataStorePre (π.pc code 138) (fun s => AddrMode.addr (.rip (π.rel32 code 31)) s ((π.pc code 138) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 138) 5 (.rip (π.rel32 code 31))) (Reg.operands [.gpr 5] [])) #v[61]
    (.nil)

theorem instr_b36_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (5, 61), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 138)
      [0x48, 0x89, 0x2D, 0x30, 0x0B, 0x01, 0x00] (o_b36_5 place___malloc_alloc_meta)
      rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (5, 61), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 139) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 138) (ForAllInputs (DataStorePre (place___malloc_alloc_meta.pc code 138) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 31)) s ((place___malloc_alloc_meta.pc code 138) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___malloc_alloc_meta.pc code 138) 5 (.rip (place___malloc_alloc_meta.rel32 code 31)))
      [.gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place___malloc_alloc_meta.pc code 138) 5 (.rip (place___malloc_alloc_meta.rel32 code 31))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x2D, 0x30, 0x0B, 0x01, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___malloc_alloc_meta.pc code 138) 0x48 (by kernel_decide) 5 (.rip (place___malloc_alloc_meta.rel32 code 31)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___malloc_alloc_meta.pc code 138) 0x48 (by kernel_decide) 5 (.rip (place___malloc_alloc_meta.rel32 code 31)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (5, 61), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 139) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b36_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 68 :=
  .letOp (n := 66) (.out (π.pc code 139) (addR64Imm32Effect (π.pc code 139) 5 0x2000) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[61]
    (.letOp (n := 67) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (addR64Imm32Effect (π.pc code 139) 5 0x2000) (Reg.operands [.gpr 5] [])) #v[61]
    (.nil))

theorem instr_b36_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (5, 61), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 139)
      [0x48, 0x81, 0xC5, 0x00, 0x20, 0x00, 0x00] (o_b36_6 place___malloc_alloc_meta)
      rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (5, 66), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 140) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 139) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 139)) (addR64Imm32Effect (place___malloc_alloc_meta.pc code 139) 5 0x2000)
      [.gpr 5] [] [.reg 5, .flags, .rip] :=
    ((addR64Imm32Effect_footprint (place___malloc_alloc_meta.pc code 139) 5 0x2000).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x81, 0xC5, 0x00, 0x20, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm32_effect_step (place___malloc_alloc_meta.pc code 139) 0x48 0xc5 0x2000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm32_effect_exact (place___malloc_alloc_meta.pc code 139) 0x48 0xc5 0x2000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f6 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (5, 66), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 140) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b36 (π : Placement) : Body LinuxUser.KernelData 68 :=
  .letOp (n := 68) (.out (π.pc code 140) (movR64R64Effect (π.pc code 140) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[66]
    (.letOp (n := 69) (.exec (π.pc code 140) (fun s => s.RIP = (π.pc code 140)) (movR64R64Effect (π.pc code 140) 7 5) (Reg.operands [.gpr 5] [])) #v[66]
    (.terminate (.br ⟨.local 37, RegMap.args [(0, 63), (2, 2), (3, 3), (4, 4), (5, 66), (6, 6), (7, 68), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩)))

theorem last_b36 (cm blockCode : CodeMap) :
    InstrLast (n := 68) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (5, 66), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 140)
      [0x48, 0x89, 0xEF] (t_b36 place___malloc_alloc_meta) := by
  have f7 := (spec_4889EF (place___malloc_alloc_meta.pc code 140)).facts
  have r7 := (spec_4889EF (place___malloc_alloc_meta.pc code 140)).run cm blockCode
  refine InstrLast.ofInside (n := 68) (InstrLastInside.out (n := 68) f7 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 69) (ρ' := rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (5, 66), (6, 6), (7, 68), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___malloc_alloc_meta.pc code 141)) f7 r7 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 70) (by kernel_rfl) (by kernel_decide))

noncomputable def t_b37 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 37)) 55⟩ { target := .local 38, kept := #v[], arity := rfl, guard := none })

noncomputable def o_b38_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 142) (cmpR64R64Effect (π.pc code 142) 5 0) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 0] []) (.flag .ZF)) #v[5, 0]
    (.letOp (n := 56) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (cmpR64R64Effect (π.pc code 142) 5 0) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 0]
    (.nil))

theorem instr_b38_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 38)) (place___malloc_alloc_meta.pc code 142)
      [0x48, 0x39, 0xC5] (o_b38_0 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 143) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 142) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 142)) (cmpR64R64Effect (place___malloc_alloc_meta.pc code 142) 5 0)
      [.gpr 5, .gpr 0] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place___malloc_alloc_meta.pc code 142) 5 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0xC5]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place___malloc_alloc_meta.pc code 142) 0x48 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place___malloc_alloc_meta.pc code 142) 0x48 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 143) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b38 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 39, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b38 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 143)
      [0x0F, 0x85, 0xE2, 0xFE, 0xFF, 0xFF] (t_b38 place___malloc_alloc_meta) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0xE2, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___malloc_alloc_meta.pc code 143) 5 0xfffffee2))
    (fun _ => (jcc_rel32_effect_exact (place___malloc_alloc_meta.pc code 143) 5 0xfffffee2))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___malloc_alloc_meta.blockAddr code 26) (fall := place___malloc_alloc_meta.blockAddr code 39) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b39_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 144) (xorR32R32Effect (π.pc code 144) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 144) (fun s => s.RIP = (π.pc code 144)) (xorR32R32Effect (π.pc code 144) 3 9 9) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b39_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 39)) (place___malloc_alloc_meta.pc code 144)
      [0x45, 0x31, 0xC9] (o_b39_0 place___malloc_alloc_meta)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 145) := by
  have f0 := (spec_4531C9 (place___malloc_alloc_meta.pc code 144)).facts
  have r0 := (spec_4531C9 (place___malloc_alloc_meta.pc code 144)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 145) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b39_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 145) (movR32Imm32Effect (π.pc code 145) 6 8 0xffffffff) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (movR32Imm32Effect (π.pc code 145) 6 8 0xffffffff) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b39_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 145)
      [0x41, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF] (o_b39_1 place___malloc_alloc_meta)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 146) := by
  have f1 := (spec_41B8FFFFFFFF (place___malloc_alloc_meta.pc code 145)).facts
  have r1 := (spec_41B8FFFFFFFF (place___malloc_alloc_meta.pc code 145)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 146) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b39_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 146) (movR32Imm32Effect (π.pc code 146) 5 1 0x32) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 146) (fun s => s.RIP = (π.pc code 146)) (movR32Imm32Effect (π.pc code 146) 5 1 0x32) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b39_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 146)
      [0xB9, 0x32, 0x00, 0x00, 0x00] (o_b39_2 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 147) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 146) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 146)) (movR32Imm32Effect (place___malloc_alloc_meta.pc code 146) 5 1 0x32)
      [] [] [.reg 1, .rip] :=
    ((movR32Imm32Effect_footprint (place___malloc_alloc_meta.pc code 146) 5 1 0x32).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB9, 0x32, 0x00, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place___malloc_alloc_meta.pc code 146) 0xb9 (by kernel_decide) 0x32) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place___malloc_alloc_meta.pc code 146) 0xb9 (by kernel_decide) 0x32) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 147) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b39_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 147) (xorR32R32Effect (π.pc code 147) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (xorR32R32Effect (π.pc code 147) 2 2 2) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b39_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 147)
      [0x31, 0xD2] (o_b39_3 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 148) := by
  have f3 := (spec_31D2 (place___malloc_alloc_meta.pc code 147)).facts
  have r3 := (spec_31D2 (place___malloc_alloc_meta.pc code 147)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 148) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b39_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 148) (movR64M64Effect (π.pc code 148) 7 (.rip (π.rel32 code 32))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 148) (ForAllInputs (DataLoadPre (π.pc code 148) (fun s => AddrMode.addr (.rip (π.rel32 code 32)) s ((π.pc code 148) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 148) 7 (.rip (π.rel32 code 32))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b39_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 148)
      [0x48, 0x8B, 0x3D, 0x04, 0x0B, 0x01, 0x00] (o_b39_4 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (7, 63), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 149) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 148) (ForAllInputs (DataLoadPre (place___malloc_alloc_meta.pc code 148) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 32)) s ((place___malloc_alloc_meta.pc code 148) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place___malloc_alloc_meta.pc code 148) 7 (.rip (place___malloc_alloc_meta.rel32 code 32)))
      [] [] [.reg 7, .rip] :=
    ((movR64M64Effect_footprint (place___malloc_alloc_meta.pc code 148) 7 (.rip (place___malloc_alloc_meta.rel32 code 32))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x3D, 0x04, 0x0B, 0x01, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___malloc_alloc_meta.pc code 148) 0x48 (by kernel_decide) 7 (.rip (place___malloc_alloc_meta.rel32 code 32)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___malloc_alloc_meta.pc code 148) 0x48 (by kernel_decide) 7 (.rip (place___malloc_alloc_meta.rel32 code 32)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (7, 63), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 149) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b39_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 149) (movR32Imm32Effect (π.pc code 149) 5 6 0x1000) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (movR32Imm32Effect (π.pc code 149) 5 6 0x1000) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b39_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (7, 63), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 149)
      [0xBE, 0x00, 0x10, 0x00, 0x00] (o_b39_5 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 65), (7, 63), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 150) := by
  have f5 := (spec_BE00100000 (place___malloc_alloc_meta.pc code 149)).facts
  have r5 := (spec_BE00100000 (place___malloc_alloc_meta.pc code 149)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 65), (7, 63), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 150) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b39 (π : Placement) : Body LinuxUser.KernelData 67 :=
  .letOp (n := 67) (.out (π.pc code 150) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 151)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 150) (ForAllInputs (DataPushPre (π.pc code 150))) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 151)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 151⟩) #v[]
    (.terminate (.call ⟨.fn "__mmap", RegMap.args [(0, 0), (1, 59), (2, 61), (3, 3), (4, 67), (5, 5), (6, 65), (7, 63), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 40, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))

theorem last_b39 (cm blockCode : CodeMap) :
    InstrLast (n := 67) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 65), (7, 63), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 150)
      [0xE8, 0x6A, 0x16, 0x00, 0x00] (t_b39 place___malloc_alloc_meta) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 150) (ForAllInputs (DataPushPre (place___malloc_alloc_meta.pc code 150))) (callEffect (fun _ => (place___malloc_alloc_meta.sym "__mmap")) (place___malloc_alloc_meta.pc code 151))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___malloc_alloc_meta.pc code 150) (place___malloc_alloc_meta.sym "__mmap") (place___malloc_alloc_meta.pc code 151)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x6A, 0x16, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___malloc_alloc_meta.pc code 150) 0x166a (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___malloc_alloc_meta.pc code 150) 0x166a (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 67) (InstrLastInside.out (n := 67) f6 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 67), (5, 5), (6, 65), (7, 63), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.sym "__mmap") f6 r6 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 69) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b40_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 151) (ForAllInputs (DataStorePre (π.pc code 151) (fun s => AddrMode.addr (.rip (π.rel32 code 34)) s ((π.pc code 151) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 151) 5 (.rip (π.rel32 code 34))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b40_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 40)) (place___malloc_alloc_meta.pc code 151)
      [0x48, 0x89, 0x2D, 0xF3, 0x0A, 0x01, 0x00] (o_b40_0 place___malloc_alloc_meta)
      rmap%[(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 152) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 151) (ForAllInputs (DataStorePre (place___malloc_alloc_meta.pc code 151) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 34)) s ((place___malloc_alloc_meta.pc code 151) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___malloc_alloc_meta.pc code 151) 5 (.rip (place___malloc_alloc_meta.rel32 code 34)))
      [.gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place___malloc_alloc_meta.pc code 151) 5 (.rip (place___malloc_alloc_meta.rel32 code 34))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x2D, 0xF3, 0x0A, 0x01, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___malloc_alloc_meta.pc code 151) 0x48 (by kernel_decide) 5 (.rip (place___malloc_alloc_meta.rel32 code 34)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___malloc_alloc_meta.pc code 151) 0x48 (by kernel_decide) 5 (.rip (place___malloc_alloc_meta.rel32 code 34)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 152) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b40_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 152) (subR64Imm32Effect (π.pc code 152) 5 0x1000) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 57) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (subR64Imm32Effect (π.pc code 152) 5 0x1000) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b40_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 152)
      [0x48, 0x81, 0xED, 0x00, 0x10, 0x00, 0x00] (o_b40_1 place___malloc_alloc_meta)
      rmap%[(1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 153) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 152) (fun s => s.RIP = (place___malloc_alloc_meta.pc code 152)) (subR64Imm32Effect (place___malloc_alloc_meta.pc code 152) 5 0x1000)
      [.gpr 5] [] [.reg 5, .flags, .rip] :=
    ((subR64Imm32Effect_footprint (place___malloc_alloc_meta.pc code 152) 5 0x1000).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x81, 0xED, 0x00, 0x10, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm32_effect_step (place___malloc_alloc_meta.pc code 152) 0x48 0xed 0x1000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm32_effect_exact (place___malloc_alloc_meta.pc code 152) 0x48 0xed 0x1000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 153) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b40 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 31, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩)

theorem last_b40 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 153)
      [0xE9, 0x33, 0xFF, 0xFF, 0xFF] (t_b40 place___malloc_alloc_meta) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x33, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___malloc_alloc_meta.pc code 153) 0xffffff33 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___malloc_alloc_meta.pc code 153) 0xffffff33 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___malloc_alloc_meta.blockAddr code 31) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b41 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 154) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 155)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 154) (ForAllInputs (DataPushPre (π.pc code 154))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 155)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 155⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 42, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

theorem last_b41 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) (entryMap (live 41)) (place___malloc_alloc_meta.pc code 154)
      [0xE8, 0x1B, 0x5E, 0x00, 0x00] (t_b41 place___malloc_alloc_meta) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 154) (ForAllInputs (DataPushPre (place___malloc_alloc_meta.pc code 154))) (callEffect (fun _ => (place___malloc_alloc_meta.sym "__errno_location")) (place___malloc_alloc_meta.pc code 155))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___malloc_alloc_meta.pc code 154) (place___malloc_alloc_meta.sym "__errno_location") (place___malloc_alloc_meta.pc code 155)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x1B, 0x5E, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___malloc_alloc_meta.pc code 154) 0x5e1b (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___malloc_alloc_meta.pc code 154) 0x5e1b (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.sym "__errno_location") f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 57) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b42_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 155) (cmpMImm8Effect (π.pc code 155) 3 32 (.base 0 .none) 0x26) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 155) (ForAllInputs (DataLoadPre (π.pc code 155) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 155) + BitVec.ofNat 64 3)) 4)) (cmpMImm8Effect (π.pc code 155) 3 32 (.base 0 .none) 0x26) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b42_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 42)) (place___malloc_alloc_meta.pc code 155)
      [0x83, 0x38, 0x26] (o_b42_0 place___malloc_alloc_meta)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 156) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 155) (ForAllInputs (DataLoadPre (place___malloc_alloc_meta.pc code 155) (fun s => AddrMode.addr (.base 0 .none) s ((place___malloc_alloc_meta.pc code 155) + BitVec.ofNat 64 3)) 4)) (cmpMImm8Effect (place___malloc_alloc_meta.pc code 155) 3 32 (.base 0 .none) 0x26)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpMImm8Effect32_footprint (place___malloc_alloc_meta.pc code 155) 3 (.base 0 .none) 0x26).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0x38, 0x26]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm8_effect_step_data (place___malloc_alloc_meta.pc code 155) (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x26)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm8_effect_exact_data (place___malloc_alloc_meta.pc code 155) (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x26)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 156) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b42 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 43, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b42 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 156)
      [0x0F, 0x84, 0x60, 0xFE, 0xFF, 0xFF] (t_b42 place___malloc_alloc_meta) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x60, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___malloc_alloc_meta.pc code 156) 4 0xfffffe60))
    (fun _ => (jcc_rel32_effect_exact (place___malloc_alloc_meta.pc code 156) 4 0xfffffe60))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___malloc_alloc_meta.blockAddr code 20) (fall := place___malloc_alloc_meta.blockAddr code 43) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b43 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 5, RegMap.args (entryMap (live 43)) 55⟩)

theorem last_b43 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) (entryMap (live 43)) (place___malloc_alloc_meta.pc code 157)
      [0xE9, 0x6C, 0xFD, 0xFF, 0xFF] (t_b43 place___malloc_alloc_meta) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x6C, 0xFD, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___malloc_alloc_meta.pc code 157) 0xfffffd6c (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___malloc_alloc_meta.pc code 157) 0xfffffd6c (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___malloc_alloc_meta.blockAddr code 5) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b44_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 158) (ForAllInputs (DataStorePre (π.pc code 158) (fun s => AddrMode.addr (.rip (π.rel32 code 36)) s ((π.pc code 158) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 158) 5 (.rip (π.rel32 code 36))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b44_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 44)) (place___malloc_alloc_meta.pc code 158)
      [0x48, 0x89, 0x2D, 0x6D, 0x07, 0x01, 0x00] (o_b44_0 place___malloc_alloc_meta)
      rmap%[(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 159) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___malloc_alloc_meta.pc code 158) (ForAllInputs (DataStorePre (place___malloc_alloc_meta.pc code 158) (fun s => AddrMode.addr (.rip (place___malloc_alloc_meta.rel32 code 36)) s ((place___malloc_alloc_meta.pc code 158) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___malloc_alloc_meta.pc code 158) 5 (.rip (place___malloc_alloc_meta.rel32 code 36)))
      [.gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place___malloc_alloc_meta.pc code 158) 5 (.rip (place___malloc_alloc_meta.rel32 code 36))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x2D, 0x6D, 0x07, 0x01, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___malloc_alloc_meta.pc code 158) 0x48 (by kernel_decide) 5 (.rip (place___malloc_alloc_meta.rel32 code 36)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___malloc_alloc_meta.pc code 158) 0x48 (by kernel_decide) 5 (.rip (place___malloc_alloc_meta.rel32 code 36)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___malloc_alloc_meta.pc code 159) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b44 (_π : Placement) : Body LinuxUser.KernelData 56 :=
  .terminate (.br ⟨.local 33, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩)

theorem last_b44 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place___malloc_alloc_meta ctx (ir place___malloc_alloc_meta)) rmap%[(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___malloc_alloc_meta.pc code 159)
      [0xE9, 0x3D, 0xFF, 0xFF, 0xFF] (t_b44 place___malloc_alloc_meta) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x3D, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___malloc_alloc_meta.pc code 159) 0xffffff3d (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___malloc_alloc_meta.pc code 159) 0xffffff3d (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 56) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___malloc_alloc_meta.blockAddr code 33) (by kernel_rfl) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__malloc_alloc_meta
