/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.__libc_realloc
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Adc
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bt
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.__libc_realloc

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_4839C1 (p : BitVec 64) :
    EngineSpec p [0x48, 0x39, 0xC1] (fun s => s.RIP = p) (cmpR64R64Effect p 1 0)
      [.gpr 1, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0xC1]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step p 0x48 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact p 0x48 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64R64Effect_footprint p 1 0).facts pre_rip)

private theorem spec_488B4520 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x45, 0x20] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s (p + BitVec.ofNat 64 4)) 8)) (movR64M64Effect p 0 (.base 5 (.d8 0x20)))
      [.gpr 5] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x45, 0x20]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 0 (.base 5 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_F7D8 (p : BitVec 64) :
    EngineSpec p [0xF7, 0xD8] (fun s => s.RIP = p) (negR32Effect p 2 0)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF7, 0xD8]) ?f
    (fun tsc pf => (StepEffectAt.of_model (neg_r32_effect_step p 0xd8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (neg_r32_effect_exact p 0xd8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((negR32Effect_footprint p 2 0).facts pre_rip)

private theorem spec_4898 (p : BitVec 64) :
    EngineSpec p [0x48, 0x98] (fun s => s.RIP = p) (cdqeEffect p 2)
      [.gpr 0] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x98]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cdqe_effect_step p 0x48 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cdqe_effect_exact p 0x48 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cdqeEffect_footprint p 2).facts pre_rip)

private theorem spec_83E01F (p : BitVec 64) :
    EngineSpec p [0x83, 0xE0, 0x1F] (fun s => s.RIP = p) (andR32Imm8Effect p 3 0 0x1f)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE0, 0x1F]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step p 0xe0 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact p 0xe0 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm8Effect_footprint p 3 0 0x1f).facts pre_rip)

private theorem spec_0FB64BFD (p : BitVec 64) :
    EngineSpec p [0x0F, 0xB6, 0x4B, 0xFD] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 3 (.d8 0xfd)) s (p + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect p 4 1 (.base 3 (.d8 0xfd)))
      [.gpr 3] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB6, 0x4B, 0xFD]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_effect_step_data p 1 (.base 3 (.d8 0xfd)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_effect_exact_data p 1 (.base 3 (.d8 0xfd)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movzxR32M8Effect_footprint p 4 1 (.base 3 (.d8 0xfd))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_89CA (p : BitVec 64) :
    EngineSpec p [0x89, 0xCA] (fun s => s.RIP = p) (movR32R32Effect p 2 2 1)
      [.gpr 1] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xCA]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step p 0xca (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact p 0xca (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 2 2 1).facts pre_rip)

private theorem spec_83E21F (p : BitVec 64) :
    EngineSpec p [0x83, 0xE2, 0x1F] (fun s => s.RIP = p) (andR32Imm8Effect p 3 2 0x1f)
      [.gpr 2] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE2, 0x1F]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step p 0xe2 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact p 0xe2 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm8Effect_footprint p 3 2 0x1f).facts pre_rip)

noncomputable def o_b63_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 240) (movR64R64Effect (π.pc code 240) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 240) (fun s => s.RIP = (π.pc code 240)) (movR64R64Effect (π.pc code 240) 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b63_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 63)) (place___libc_realloc.pc code 240)
      [0x48, 0x89, 0xD1] (o_b63_0 place___libc_realloc)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 241) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 240) (fun s => s.RIP = (place___libc_realloc.pc code 240)) (movR64R64Effect (place___libc_realloc.pc code 240) 1 2)
      [.gpr 2] [] [.reg 1, .rip] :=
    ((movR64R64Effect_footprint (place___libc_realloc.pc code 240) 1 2).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xD1]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___libc_realloc.pc code 240) 0x48 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___libc_realloc.pc code 240) 0x48 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 241) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 241) (subR64R64Effect (π.pc code 241) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 3] []) (.reg (.gpr 1))) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 241) (fun s => s.RIP = (π.pc code 241)) (subR64R64Effect (π.pc code 241) 1 3) (Reg.operands [.gpr 1, .gpr 3] [])) #v[55, 3]
    (.nil))

theorem instr_b63_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 241)
      [0x48, 0x29, 0xD9] (o_b63_1 place___libc_realloc)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 242) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 241) (fun s => s.RIP = (place___libc_realloc.pc code 241)) (subR64R64Effect (place___libc_realloc.pc code 241) 1 3)
      [.gpr 1, .gpr 3] [] [.reg 1, .flags, .rip] :=
    ((subR64R64Effect_footprint (place___libc_realloc.pc code 241) 1 3).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x29, 0xD9]) f1
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step (place___libc_realloc.pc code 241) 0x48 0xd9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact (place___libc_realloc.pc code 241) 0x48 0xd9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 242) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 242) (cmpR64R64Effect (π.pc code 242) 1 0) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 0] []) (.flag .CF)) #v[57, 0]
    (.letOp (n := 60) (.exec (π.pc code 242) (fun s => s.RIP = (π.pc code 242)) (cmpR64R64Effect (π.pc code 242) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[57, 0]
    (.nil))

theorem instr_b63_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 242)
      [0x48, 0x39, 0xC1] (o_b63_2 place___libc_realloc)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 243) := by
  have f2 := (spec_4839C1 (place___libc_realloc.pc code 242)).facts
  have r2 := (spec_4839C1 (place___libc_realloc.pc code 242)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 243) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b63 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 3)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 65, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 64, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b63 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 243)
      [0x73, 0x01] (t_b63 place___libc_realloc) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x73, 0x01])
    (fun _ => (jcc_rel8_effect_step (place___libc_realloc.pc code 243) 3 0x1))
    (fun _ => (jcc_rel8_effect_exact (place___libc_realloc.pc code 243) 3 0x1))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___libc_realloc.blockAddr code 65) (fall := place___libc_realloc.blockAddr code 64) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b64 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 64)) 55⟩ { target := .local 64, kept := #v[], arity := rfl, guard := none })

noncomputable def o_b65_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 245) (movR64R64Effect (π.pc code 245) 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 2] []) (.reg (.gpr 13))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 245) (fun s => s.RIP = (π.pc code 245)) (movR64R64Effect (π.pc code 245) 13 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b65_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 65)) (place___libc_realloc.pc code 245)
      [0x49, 0x89, 0xD5] (o_b65_0 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 246) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 245) (fun s => s.RIP = (place___libc_realloc.pc code 245)) (movR64R64Effect (place___libc_realloc.pc code 245) 13 2)
      [.gpr 2] [] [.reg 13, .rip] :=
    ((movR64R64Effect_footprint (place___libc_realloc.pc code 245) 13 2).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xD5]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___libc_realloc.pc code 245) 0x49 0xd5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___libc_realloc.pc code 245) 0x49 0xd5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 246) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b65_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 246) (subR64R64Effect (π.pc code 246) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 246) (fun s => s.RIP = (π.pc code 246)) (subR64R64Effect (π.pc code 246) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[55, 0]
    (.nil))

theorem instr_b65_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 246)
      [0x49, 0x29, 0xC5] (o_b65_1 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 247) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 246) (fun s => s.RIP = (place___libc_realloc.pc code 246)) (subR64R64Effect (place___libc_realloc.pc code 246) 13 0)
      [.gpr 13, .gpr 0] [] [.reg 13, .flags, .rip] :=
    ((subR64R64Effect_footprint (place___libc_realloc.pc code 246) 13 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x29, 0xC5]) f1
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step (place___libc_realloc.pc code 246) 0x49 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact (place___libc_realloc.pc code 246) 0x49 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 247) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b65_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 247) (cmpM8Imm8Effect (π.pc code 247) 5 (.base 13 (.d8 0x0)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 13] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 247) (ForAllInputs (DataLoadPre (π.pc code 247) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 247) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 247) 5 (.base 13 (.d8 0x0)) 0x0) (Reg.operands [.gpr 13] [])) #v[57]
    (.nil))

theorem instr_b65_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 247)
      [0x41, 0x80, 0x7D, 0x00, 0x00] (o_b65_2 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 248) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 247) (ForAllInputs (DataLoadPre (place___libc_realloc.pc code 247) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((place___libc_realloc.pc code 247) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (place___libc_realloc.pc code 247) 5 (.base 13 (.d8 0x0)) 0x0)
      [.gpr 13] [] [.flags, .rip] :=
    ((cmpM8Imm8Effect_footprint (place___libc_realloc.pc code 247) 5 (.base 13 (.d8 0x0)) 0x0).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x80, 0x7D, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m8_imm8_rex_effect_step_data (place___libc_realloc.pc code 247) 0x41 (by kernel_decide) (.base 13 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m8_imm8_rex_effect_exact_data (place___libc_realloc.pc code 247) 0x41 (by kernel_decide) (.base 13 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 248) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b65 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 67, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 66, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b65 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 248)
      [0x74, 0x01] (t_b65 place___libc_realloc) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x01])
    (fun _ => (jcc_rel8_effect_step (place___libc_realloc.pc code 248) 4 0x1))
    (fun _ => (jcc_rel8_effect_exact (place___libc_realloc.pc code 248) 4 0x1))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___libc_realloc.blockAddr code 67) (fall := place___libc_realloc.blockAddr code 66) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b66 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 66)) 55⟩ { target := .local 66, kept := #v[], arity := rfl, guard := none })

noncomputable def o_b67_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 250) (cmpM8Imm8Effect (π.pc code 250) 3 (.base 2 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 250) (ForAllInputs (DataLoadPre (π.pc code 250) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 250) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 250) 3 (.base 2 .none) 0x0) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b67_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 67)) (place___libc_realloc.pc code 250)
      [0x80, 0x3A, 0x00] (o_b67_0 place___libc_realloc)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 251) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 250) (ForAllInputs (DataLoadPre (place___libc_realloc.pc code 250) (fun s => AddrMode.addr (.base 2 .none) s ((place___libc_realloc.pc code 250) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (place___libc_realloc.pc code 250) 3 (.base 2 .none) 0x0)
      [.gpr 2] [] [.flags, .rip] :=
    ((cmpM8Imm8Effect_footprint (place___libc_realloc.pc code 250) 3 (.base 2 .none) 0x0).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x80, 0x3A, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m8_imm8_effect_step_data (place___libc_realloc.pc code 250) (.base 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m8_imm8_effect_exact_data (place___libc_realloc.pc code 250) (.base 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 251) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b67 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 69, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 68, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b67 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 251)
      [0x74, 0x01] (t_b67 place___libc_realloc) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x01])
    (fun _ => (jcc_rel8_effect_step (place___libc_realloc.pc code 251) 4 0x1))
    (fun _ => (jcc_rel8_effect_exact (place___libc_realloc.pc code 251) 4 0x1))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___libc_realloc.blockAddr code 69) (fall := place___libc_realloc.blockAddr code 68) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b68 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 68)) 55⟩ { target := .local 68, kept := #v[], arity := rfl, guard := none })

noncomputable def o_b69_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 253) (movzxR32M16Effect (π.pc code 253) 4 7 (.base 5 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 253) (ForAllInputs (DataLoadPre (π.pc code 253) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 253) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 253) 4 7 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b69_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 69)) (place___libc_realloc.pc code 253)
      [0x0F, 0xB7, 0x7D, 0x20] (o_b69_0 place___libc_realloc)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 254) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 253) (ForAllInputs (DataLoadPre (place___libc_realloc.pc code 253) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((place___libc_realloc.pc code 253) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (place___libc_realloc.pc code 253) 4 7 (.base 5 (.d8 0x20)))
      [.gpr 5] [] [.reg 7, .rip] :=
    ((movzxR32M16Effect_footprint (place___libc_realloc.pc code 253) 4 7 (.base 5 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB7, 0x7D, 0x20]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m16_effect_step_data (place___libc_realloc.pc code 253) 7 (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m16_effect_exact_data (place___libc_realloc.pc code 253) 7 (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 254) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 254) (movR32Imm32Effect (π.pc code 254) 5 0 0x1ffeb) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 254) (fun s => s.RIP = (π.pc code 254)) (movR32Imm32Effect (π.pc code 254) 5 0 0x1ffeb) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b69_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 254)
      [0xB8, 0xEB, 0xFF, 0x01, 0x00] (o_b69_1 place___libc_realloc)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 255) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 254) (fun s => s.RIP = (place___libc_realloc.pc code 254)) (movR32Imm32Effect (place___libc_realloc.pc code 254) 5 0 0x1ffeb)
      [] [] [.reg 0, .rip] :=
    ((movR32Imm32Effect_footprint (place___libc_realloc.pc code 254) 5 0 0x1ffeb).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0xEB, 0xFF, 0x01, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place___libc_realloc.pc code 254) 0xb8 (by kernel_decide) 0x1ffeb) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place___libc_realloc.pc code 254) 0xb8 (by kernel_decide) 0x1ffeb) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 255) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 255) (movR32R32Effect (π.pc code 255) 2 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 255) (fun s => s.RIP = (π.pc code 255)) (movR32R32Effect (π.pc code 255) 2 6 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.nil))

theorem instr_b69_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 255)
      [0x89, 0xFE] (o_b69_2 place___libc_realloc)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 256) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 255) (fun s => s.RIP = (place___libc_realloc.pc code 255)) (movR32R32Effect (place___libc_realloc.pc code 255) 2 6 7)
      [.gpr 7] [] [.reg 6, .rip] :=
    ((movR32R32Effect_footprint (place___libc_realloc.pc code 255) 2 6 7).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xFE]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place___libc_realloc.pc code 255) 0xfe (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place___libc_realloc.pc code 255) 0xfe (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 256) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 256) (shrR16Effect (π.pc code 256) 4 6 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 256) (fun s => s.RIP = (π.pc code 256)) (shrR16Effect (π.pc code 256) 4 6 6) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.nil))

theorem instr_b69_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 256)
      [0x66, 0xC1, 0xEE, 0x06] (o_b69_3 place___libc_realloc)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 257) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 256) (fun s => s.RIP = (place___libc_realloc.pc code 256)) (shrR16Effect (place___libc_realloc.pc code 256) 4 6 6)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    ((shrR16Effect_footprint (place___libc_realloc.pc code 256) 4 6 6).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0xC1, 0xEE, 0x06]) f3
    (fun tsc pf => (StepEffectAt.of_model (shr_r16_imm8_effect_step (place___libc_realloc.pc code 256) 0xee 0x6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r16_imm8_effect_exact (place___libc_realloc.pc code 256) 0xee 0x6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 257) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 257) (andR32Imm8Effect (π.pc code 257) 3 6 0x3f) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 257) (fun s => s.RIP = (π.pc code 257)) (andR32Imm8Effect (π.pc code 257) 3 6 0x3f) (Reg.operands [.gpr 6] [])) #v[61]
    (.nil))

theorem instr_b69_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 257)
      [0x83, 0xE6, 0x3F] (o_b69_4 place___libc_realloc)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 258) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 257) (fun s => s.RIP = (place___libc_realloc.pc code 257)) (andR32Imm8Effect (place___libc_realloc.pc code 257) 3 6 0x3f)
      [.gpr 6] [] [.reg 6, .flags, .rip] :=
    ((andR32Imm8Effect_footprint (place___libc_realloc.pc code 257) 3 6 0x3f).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE6, 0x3F]) f4
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step (place___libc_realloc.pc code 257) 0xe6 0x3f (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact (place___libc_realloc.pc code 257) 0xe6 0x3f (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 258) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 68 :=
  .letOp (n := 65) (.out (π.pc code 258) (cmpR64R64Effect (π.pc code 258) 1 0) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 0] []) (.flag .CF)) #v[1, 57]
    (.letOp (n := 66) (.out (π.pc code 258) (cmpR64R64Effect (π.pc code 258) 1 0) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 0] []) (.flag .ZF)) #v[1, 57]
    (.letOp (n := 67) (.exec (π.pc code 258) (fun s => s.RIP = (π.pc code 258)) (cmpR64R64Effect (π.pc code 258) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 57]
    (.nil)))

theorem instr_b69_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 258)
      [0x48, 0x39, 0xC1] (o_b69_5 place___libc_realloc)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 259) := by
  have f5 := (spec_4839C1 (place___libc_realloc.pc code 258)).facts
  have r5 := (spec_4839C1 (place___libc_realloc.pc code 258)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 66) f5 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 259) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 70 :=
  .letOp (n := 68) (.out (π.pc code 259) (atFlags (condHolds 6) (cmovR64R64Effect (π.pc code 259) 4 0 1)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 0))) #v[57, 1, 65, 66]
    (.letOp (n := 69) (.exec (π.pc code 259) (fun s => s.RIP = (π.pc code 259)) (atFlags (condHolds 6) (cmovR64R64Effect (π.pc code 259) 4 0 1)) (Reg.operands [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[57, 1, 65, 66]
    (.nil))

theorem instr_b69_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 259)
      [0x48, 0x0F, 0x46, 0xC1] (o_b69_6 place___libc_realloc)
      rmap%[(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 260) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 259) (fun s => s.RIP = (place___libc_realloc.pc code 259)) (atFlags (condHolds 6) (cmovR64R64Effect (place___libc_realloc.pc code 259) 4 0 1))
      [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF] [.reg 0, .rip] :=
    ((cmovR64R64Effect_footprint (place___libc_realloc.pc code 259) 4 0 1 6).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x0F, 0x46, 0xC1]) f6
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step (place___libc_realloc.pc code 259) 6 0x48 (by kernel_decide) 0xc1 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact (place___libc_realloc.pc code 259) 6 0x48 (by kernel_decide) 0xc1 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f6 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 260) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 72 :=
  .letOp (n := 70) (.out (π.pc code 260) (cmpR64R64Effect (π.pc code 260) 0 12) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 12] []) (.flag .CF)) #v[68, 12]
    (.letOp (n := 71) (.exec (π.pc code 260) (fun s => s.RIP = (π.pc code 260)) (cmpR64R64Effect (π.pc code 260) 0 12) (Reg.operands [.gpr 0, .gpr 12] [])) #v[68, 12]
    (.nil))

theorem instr_b69_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 260)
      [0x4C, 0x39, 0xE0] (o_b69_7 place___libc_realloc)
      rmap%[(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 261) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 260) (fun s => s.RIP = (place___libc_realloc.pc code 260)) (cmpR64R64Effect (place___libc_realloc.pc code 260) 0 12)
      [.gpr 0, .gpr 12] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place___libc_realloc.pc code 260) 0 12).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x39, 0xE0]) f7
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place___libc_realloc.pc code 260) 0x4c 0xe0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place___libc_realloc.pc code 260) 0x4c 0xe0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f7 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 261) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b69 (_π : Placement) : Body LinuxUser.KernelData 72 :=
  .letOp (n := 72) (.pure (condOp 3)) #v[70]
    (.terminate (.condBr (Fin.last 72) ⟨.local 39, RegMap.args [(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 70, RegMap.args [(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩))

theorem last_b69 (cm blockCode : CodeMap) :
    InstrLast (n := 72) engineMachine cm blockCode (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) rmap%[(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 261)
      [0x0F, 0x83, 0x1B, 0xFE, 0xFF, 0xFF] (t_b69 place___libc_realloc) := by
  have r8 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x83, 0x1B, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___libc_realloc.pc code 261) 3 0xfffffe1b))
    (fun _ => (jcc_rel32_effect_exact (place___libc_realloc.pc code 261) 3 0xfffffe1b))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 72) r8 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___libc_realloc.blockAddr code 39) (fall := place___libc_realloc.blockAddr code 70) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b70_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 262) (cmpR64Imm32Effect (π.pc code 262) 12 0x1ffeb) (EffectPart.reads (.flag .CF) [.gpr 12] []) (.flag .CF)) #v[12]
    (.letOp (n := 56) (.out (π.pc code 262) (cmpR64Imm32Effect (π.pc code 262) 12 0x1ffeb) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 262) (fun s => s.RIP = (π.pc code 262)) (cmpR64Imm32Effect (π.pc code 262) 12 0x1ffeb) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil)))

theorem instr_b70_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 70)) (place___libc_realloc.pc code 262)
      [0x49, 0x81, 0xFC, 0xEB, 0xFF, 0x01, 0x00] (o_b70_0 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 263) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 262) (fun s => s.RIP = (place___libc_realloc.pc code 262)) (cmpR64Imm32Effect (place___libc_realloc.pc code 262) 12 0x1ffeb)
      [.gpr 12] [] [.flags, .rip] :=
    ((cmpR64Imm32Effect_footprint (place___libc_realloc.pc code 262) 12 0x1ffeb).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x81, 0xFC, 0xEB, 0xFF, 0x01, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm32_effect_step (place___libc_realloc.pc code 262) 0x49 0xfc 0x1ffeb (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm32_effect_exact (place___libc_realloc.pc code 262) 0x49 0xfc 0x1ffeb (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 263) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b70 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 71, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩))

theorem last_b70 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 263)
      [0x0F, 0x86, 0xB3, 0xFE, 0xFF, 0xFF] (t_b70 place___libc_realloc) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x86, 0xB3, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___libc_realloc.pc code 263) 6 0xfffffeb3))
    (fun _ => (jcc_rel32_effect_exact (place___libc_realloc.pc code 263) 6 0xfffffeb3))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 58) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___libc_realloc.blockAddr code 45) (fall := place___libc_realloc.blockAddr code 71) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b71_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 264) (cmpR8Imm8Effect (π.pc code 264) 4 6 0x2f) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 56) (.out (π.pc code 264) (cmpR8Imm8Effect (π.pc code 264) 4 6 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 264) (fun s => s.RIP = (π.pc code 264)) (cmpR8Imm8Effect (π.pc code 264) 4 6 0x2f) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil)))

theorem instr_b71_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 71)) (place___libc_realloc.pc code 264)
      [0x40, 0x80, 0xFE, 0x2F] (o_b71_0 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 265) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 264) (fun s => s.RIP = (place___libc_realloc.pc code 264)) (cmpR8Imm8Effect (place___libc_realloc.pc code 264) 4 6 0x2f)
      [.gpr 6] [] [.flags, .rip] :=
    ((cmpR8Imm8Effect_footprint (place___libc_realloc.pc code 264) 4 6 0x2f).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x40, 0x80, 0xFE, 0x2F]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r8_imm8_rex_effect_step (place___libc_realloc.pc code 264) 0x40 0xfe 0x2f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r8_imm8_rex_effect_exact (place___libc_realloc.pc code 264) 0x40 0xfe 0x2f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 265) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b71 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 72, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩))

theorem last_b71 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 265)
      [0x0F, 0x86, 0xA9, 0xFE, 0xFF, 0xFF] (t_b71 place___libc_realloc) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x86, 0xA9, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___libc_realloc.pc code 265) 6 0xfffffea9))
    (fun _ => (jcc_rel32_effect_exact (place___libc_realloc.pc code 265) 6 0xfffffea9))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 58) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___libc_realloc.blockAddr code 45) (fall := place___libc_realloc.blockAddr code 72) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b72_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 266) (notR32Effect (π.pc code 266) 2 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 266) (fun s => s.RIP = (π.pc code 266)) (notR32Effect (π.pc code 266) 2 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b72_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 72)) (place___libc_realloc.pc code 266)
      [0xF7, 0xD7] (o_b72_0 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 267) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 266) (fun s => s.RIP = (place___libc_realloc.pc code 266)) (notR32Effect (place___libc_realloc.pc code 266) 2 7)
      [.gpr 7] [] [.reg 7, .rip] :=
    ((notR32Effect_footprint (place___libc_realloc.pc code 266) 2 7).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF7, 0xD7]) f0
    (fun tsc pf => (StepEffectAt.of_model (not_r32_effect_step (place___libc_realloc.pc code 266) 0xd7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (not_r32_effect_exact (place___libc_realloc.pc code 266) 0xd7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 267) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b72_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 267) (testR16Imm16Effect (π.pc code 267) 5 7 0xfc0) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 267) (fun s => s.RIP = (π.pc code 267)) (testR16Imm16Effect (π.pc code 267) 5 7 0xfc0) (Reg.operands [.gpr 7] [])) #v[55]
    (.nil))

theorem instr_b72_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 267)
      [0x66, 0xF7, 0xC7, 0xC0, 0x0F] (o_b72_1 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 268) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 267) (fun s => s.RIP = (place___libc_realloc.pc code 267)) (testR16Imm16Effect (place___libc_realloc.pc code 267) 5 7 0xfc0)
      [.gpr 7] [] [.flags, .rip] :=
    ((testR16Imm16Effect_footprint (place___libc_realloc.pc code 267) 5 7 0xfc0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0xF7, 0xC7, 0xC0, 0x0F]) f1
    (fun tsc pf => (StepEffectAt.of_model (test_r16_imm16_effect_step (place___libc_realloc.pc code 267) 0xc7 0xfc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r16_imm16_effect_exact (place___libc_realloc.pc code 267) 0xc7 0xfc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 268) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b72 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 74, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 73, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b72 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 268)
      [0x74, 0x01] (t_b72 place___libc_realloc) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x01])
    (fun _ => (jcc_rel8_effect_step (place___libc_realloc.pc code 268) 4 0x1))
    (fun _ => (jcc_rel8_effect_exact (place___libc_realloc.pc code 268) 4 0x1))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___libc_realloc.blockAddr code 74) (fall := place___libc_realloc.blockAddr code 73) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b73 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 73)) 55⟩ { target := .local 73, kept := #v[], arity := rfl, guard := none })

noncomputable def o_b74_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 270) (movR64R64Effect (π.pc code 270) 14 3) (EffectPart.reads (.reg (.gpr 14)) [.gpr 3] []) (.reg (.gpr 14))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 270) (fun s => s.RIP = (π.pc code 270)) (movR64R64Effect (π.pc code 270) 14 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b74_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 74)) (place___libc_realloc.pc code 270)
      [0x49, 0x89, 0xDE] (o_b74_0 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 271) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 270) (fun s => s.RIP = (place___libc_realloc.pc code 270)) (movR64R64Effect (place___libc_realloc.pc code 270) 14 3)
      [.gpr 3] [] [.reg 14, .rip] :=
    ((movR64R64Effect_footprint (place___libc_realloc.pc code 270) 14 3).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xDE]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___libc_realloc.pc code 270) 0x49 0xde (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___libc_realloc.pc code 270) 0x49 0xde (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 271) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b74_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 271) (movR64M64Effect (π.pc code 271) 6 (.base 5 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 271) (ForAllInputs (DataLoadPre (π.pc code 271) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 271) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 271) 6 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b74_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 271)
      [0x48, 0x8B, 0x75, 0x20] (o_b74_1 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 272) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 271) (ForAllInputs (DataLoadPre (place___libc_realloc.pc code 271) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((place___libc_realloc.pc code 271) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place___libc_realloc.pc code 271) 6 (.base 5 (.d8 0x20)))
      [.gpr 5] [] [.reg 6, .rip] :=
    ((movR64M64Effect_footprint (place___libc_realloc.pc code 271) 6 (.base 5 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x75, 0x20]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___libc_realloc.pc code 271) 0x48 (by kernel_decide) 6 (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___libc_realloc.pc code 271) 0x48 (by kernel_decide) 6 (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 272) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b74_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 272) (movR64M64Effect (π.pc code 272) 7 (.base 5 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 272) (ForAllInputs (DataLoadPre (π.pc code 272) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 272) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 272) 7 (.base 5 (.d8 0x10))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b74_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 272)
      [0x48, 0x8B, 0x7D, 0x10] (o_b74_2 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 273) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 272) (ForAllInputs (DataLoadPre (place___libc_realloc.pc code 272) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((place___libc_realloc.pc code 272) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place___libc_realloc.pc code 272) 7 (.base 5 (.d8 0x10)))
      [.gpr 5] [] [.reg 7, .rip] :=
    ((movR64M64Effect_footprint (place___libc_realloc.pc code 272) 7 (.base 5 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x7D, 0x10]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___libc_realloc.pc code 272) 0x48 (by kernel_decide) 7 (.base 5 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___libc_realloc.pc code 272) 0x48 (by kernel_decide) 7 (.base 5 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 273) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b74_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 273) (subR64R64Effect (π.pc code 273) 14 8) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 8] []) (.reg (.gpr 14))) #v[55, 8]
    (.letOp (n := 62) (.exec (π.pc code 273) (fun s => s.RIP = (π.pc code 273)) (subR64R64Effect (π.pc code 273) 14 8) (Reg.operands [.gpr 14, .gpr 8] [])) #v[55, 8]
    (.nil))

theorem instr_b74_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 273)
      [0x4D, 0x29, 0xC6] (o_b74_3 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 274) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 273) (fun s => s.RIP = (place___libc_realloc.pc code 273)) (subR64R64Effect (place___libc_realloc.pc code 273) 14 8)
      [.gpr 14, .gpr 8] [] [.reg 14, .flags, .rip] :=
    ((subR64R64Effect_footprint (place___libc_realloc.pc code 273) 14 8).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x29, 0xC6]) f3
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step (place___libc_realloc.pc code 273) 0x4d 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact (place___libc_realloc.pc code 273) 0x4d 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 274) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b74_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 274) (leaR64Effect (π.pc code 274) 8 (.sib 14 (some 12) 0 (.d32 0x1013))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 14, .gpr 12] []) (.reg (.gpr 8))) #v[61, 12]
    (.letOp (n := 64) (.exec (π.pc code 274) (fun s => s.RIP = (π.pc code 274)) (leaR64Effect (π.pc code 274) 8 (.sib 14 (some 12) 0 (.d32 0x1013))) (Reg.operands [.gpr 14, .gpr 12] [])) #v[61, 12]
    (.nil))

theorem instr_b74_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 274)
      [0x4F, 0x8D, 0x84, 0x26, 0x13, 0x10, 0x00, 0x00] (o_b74_4 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 275) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 274) (fun s => s.RIP = (place___libc_realloc.pc code 274)) (leaR64Effect (place___libc_realloc.pc code 274) 8 (.sib 14 (some 12) 0 (.d32 0x1013)))
      [.gpr 14, .gpr 12] [] [.reg 8, .rip] :=
    ((leaR64Effect_footprint (place___libc_realloc.pc code 274) 8 (.sib 14 (some 12) 0 (.d32 0x1013))).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4F, 0x8D, 0x84, 0x26, 0x13, 0x10, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___libc_realloc.pc code 274) 0x4f (by kernel_decide) 0 (.sib 14 (some 12) 0 (.d32 0x1013)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___libc_realloc.pc code 274) 0x4f (by kernel_decide) 0 (.sib 14 (some 12) 0 (.d32 0x1013)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 275) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b74_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 275) (andR64Imm32Effect (π.pc code 275) 6 0xfffff000) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 66) (.exec (π.pc code 275) (fun s => s.RIP = (π.pc code 275)) (andR64Imm32Effect (π.pc code 275) 6 0xfffff000) (Reg.operands [.gpr 6] [])) #v[57]
    (.nil))

theorem instr_b74_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 275)
      [0x48, 0x81, 0xE6, 0x00, 0xF0, 0xFF, 0xFF] (o_b74_5 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 276) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 275) (fun s => s.RIP = (place___libc_realloc.pc code 275)) (andR64Imm32Effect (place___libc_realloc.pc code 275) 6 0xfffff000)
      [.gpr 6] [] [.reg 6, .flags, .rip] :=
    ((andR64Imm32Effect_footprint (place___libc_realloc.pc code 275) 6 0xfffff000).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x81, 0xE6, 0x00, 0xF0, 0xFF, 0xFF]) f5
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm32_effect_step (place___libc_realloc.pc code 275) 0x48 0xe6 0xfffff000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm32_effect_exact (place___libc_realloc.pc code 275) 0x48 0xe6 0xfffff000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 276) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b74_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 276) (movR64R64Effect (π.pc code 276) 15 8) (EffectPart.reads (.reg (.gpr 15)) [.gpr 8] []) (.reg (.gpr 15))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 276) (fun s => s.RIP = (π.pc code 276)) (movR64R64Effect (π.pc code 276) 15 8) (Reg.operands [.gpr 8] [])) #v[63]
    (.nil))

theorem instr_b74_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 276)
      [0x4D, 0x89, 0xC7] (o_b74_6 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 277) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 276) (fun s => s.RIP = (place___libc_realloc.pc code 276)) (movR64R64Effect (place___libc_realloc.pc code 276) 15 8)
      [.gpr 8] [] [.reg 15, .rip] :=
    ((movR64R64Effect_footprint (place___libc_realloc.pc code 276) 15 8).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x89, 0xC7]) f6
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___libc_realloc.pc code 276) 0x4d 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___libc_realloc.pc code 276) 0x4d 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 277) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b74_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 277) (andR64Imm32Effect (π.pc code 277) 15 0xfffff000) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 277) (fun s => s.RIP = (π.pc code 277)) (andR64Imm32Effect (π.pc code 277) 15 0xfffff000) (Reg.operands [.gpr 15] [])) #v[67]
    (.nil))

theorem instr_b74_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 277)
      [0x49, 0x81, 0xE7, 0x00, 0xF0, 0xFF, 0xFF] (o_b74_7 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 278) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 277) (fun s => s.RIP = (place___libc_realloc.pc code 277)) (andR64Imm32Effect (place___libc_realloc.pc code 277) 15 0xfffff000)
      [.gpr 15] [] [.reg 15, .flags, .rip] :=
    ((andR64Imm32Effect_footprint (place___libc_realloc.pc code 277) 15 0xfffff000).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x81, 0xE7, 0x00, 0xF0, 0xFF, 0xFF]) f7
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm32_effect_step (place___libc_realloc.pc code 277) 0x49 0xe7 0xfffff000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm32_effect_exact (place___libc_realloc.pc code 277) 0x49 0xe7 0xfffff000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 278) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b74_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 278) (cmpR64R64Effect (π.pc code 278) 6 15) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 15] []) (.flag .ZF)) #v[65, 69]
    (.letOp (n := 72) (.exec (π.pc code 278) (fun s => s.RIP = (π.pc code 278)) (cmpR64R64Effect (π.pc code 278) 6 15) (Reg.operands [.gpr 6, .gpr 15] [])) #v[65, 69]
    (.nil))

theorem instr_b74_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 278)
      [0x4C, 0x39, 0xFE] (o_b74_8 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 69), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 279) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 278) (fun s => s.RIP = (place___libc_realloc.pc code 278)) (cmpR64R64Effect (place___libc_realloc.pc code 278) 6 15)
      [.gpr 6, .gpr 15] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place___libc_realloc.pc code 278) 6 15).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x39, 0xFE]) f8
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place___libc_realloc.pc code 278) 0x4c 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place___libc_realloc.pc code 278) 0x4c 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 69), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 279) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b74 (_π : Placement) : Body LinuxUser.KernelData 73 :=
  .letOp (n := 73) (.pure (condOp 5)) #v[71]
    (.terminate (.condBr (Fin.last 73) ⟨.local 56, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 69), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ ⟨.local 75, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 69), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))

theorem last_b74 (cm blockCode : CodeMap) :
    InstrLast (n := 73) engineMachine cm blockCode (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 69), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 279)
      [0x0F, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (t_b74 place___libc_realloc) := by
  have r9 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0xF0, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___libc_realloc.pc code 279) 5 0xfffffef0))
    (fun _ => (jcc_rel32_effect_exact (place___libc_realloc.pc code 279) 5 0xfffffef0))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 73) r9 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___libc_realloc.blockAddr code 56) (fall := place___libc_realloc.blockAddr code 75) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b75_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 280) (cmpR64Imm8Effect (π.pc code 280) 7 0xff) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 280) (fun s => s.RIP = (π.pc code 280)) (cmpR64Imm8Effect (π.pc code 280) 7 0xff) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b75_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 75)) (place___libc_realloc.pc code 280)
      [0x48, 0x83, 0xFF, 0xFF] (o_b75_0 place___libc_realloc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 281) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 280) (fun s => s.RIP = (place___libc_realloc.pc code 280)) (cmpR64Imm8Effect (place___libc_realloc.pc code 280) 7 0xff)
      [.gpr 7] [] [.flags, .rip] :=
    ((cmpR64Imm8Effect_footprint (place___libc_realloc.pc code 280) 7 0xff).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xFF, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step (place___libc_realloc.pc code 280) 0x48 0xff 0xff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact (place___libc_realloc.pc code 280) 0x48 0xff 0xff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 281) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b75 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 76, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b75 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 281)
      [0x0F, 0x84, 0x65, 0xFE, 0xFF, 0xFF] (t_b75 place___libc_realloc) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x65, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___libc_realloc.pc code 281) 4 0xfffffe65))
    (fun _ => (jcc_rel32_effect_exact (place___libc_realloc.pc code 281) 4 0xfffffe65))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___libc_realloc.blockAddr code 45) (fall := place___libc_realloc.blockAddr code 76) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b76_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 282) (movR64M64Effect (π.pc code 282) 0 (.base 5 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 282) (ForAllInputs (DataLoadPre (π.pc code 282) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 282) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 282) 0 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b76_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 76)) (place___libc_realloc.pc code 282)
      [0x48, 0x8B, 0x45, 0x20] (o_b76_0 place___libc_realloc)
      rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 283) := by
  have f0 := (spec_488B4520 (place___libc_realloc.pc code 282)).facts
  have r0 := (spec_488B4520 (place___libc_realloc.pc code 282)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 283) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 283) (ForAllInputs (DataStorePre (π.pc code 283) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 283) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 283) 7 (.base 5 (.d8 0x10))) (Reg.operands [.gpr 7, .gpr 5] [])) #v[7, 5]
    (.nil)

theorem instr_b76_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 283)
      [0x48, 0x89, 0x7D, 0x10] (o_b76_1 place___libc_realloc)
      rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 284) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 283) (ForAllInputs (DataStorePre (place___libc_realloc.pc code 283) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((place___libc_realloc.pc code 283) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place___libc_realloc.pc code 283) 7 (.base 5 (.d8 0x10)))
      [.gpr 7, .gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place___libc_realloc.pc code 283) 7 (.base 5 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x7D, 0x10]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___libc_realloc.pc code 283) 0x48 (by kernel_decide) 7 (.base 5 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___libc_realloc.pc code 283) 0x48 (by kernel_decide) 7 (.base 5 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 284) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b76_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 284) (subR64Imm8Effect (π.pc code 284) 15 0x14) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 59) (.exec (π.pc code 284) (fun s => s.RIP = (π.pc code 284)) (subR64Imm8Effect (π.pc code 284) 15 0x14) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b76_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 284)
      [0x49, 0x83, 0xEF, 0x14] (o_b76_2 place___libc_realloc)
      rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 285) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 284) (fun s => s.RIP = (place___libc_realloc.pc code 284)) (subR64Imm8Effect (place___libc_realloc.pc code 284) 15 0x14)
      [.gpr 15] [] [.reg 15, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place___libc_realloc.pc code 284) 15 0x14).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x83, 0xEF, 0x14]) f2
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place___libc_realloc.pc code 284) 0x49 0xef 0x14 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place___libc_realloc.pc code 284) 0x49 0xef 0x14 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 285) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 285) (addR64Imm8Effect (π.pc code 285) 7 0x10) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 61) (.exec (π.pc code 285) (fun s => s.RIP = (π.pc code 285)) (addR64Imm8Effect (π.pc code 285) 7 0x10) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b76_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 285)
      [0x48, 0x83, 0xC7, 0x10] (o_b76_3 place___libc_realloc)
      rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 286) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 285) (fun s => s.RIP = (place___libc_realloc.pc code 285)) (addR64Imm8Effect (place___libc_realloc.pc code 285) 7 0x10)
      [.gpr 7] [] [.reg 7, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place___libc_realloc.pc code 285) 7 0x10).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC7, 0x10]) f3
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place___libc_realloc.pc code 285) 0x48 0xc7 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place___libc_realloc.pc code 285) 0x48 0xc7 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 286) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 286) (andR64Imm32Effect (π.pc code 286) 8 0xfffff000) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 63) (.exec (π.pc code 286) (fun s => s.RIP = (π.pc code 286)) (andR64Imm32Effect (π.pc code 286) 8 0xfffff000) (Reg.operands [.gpr 8] [])) #v[8]
    (.nil))

theorem instr_b76_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 286)
      [0x49, 0x81, 0xE0, 0x00, 0xF0, 0xFF, 0xFF] (o_b76_4 place___libc_realloc)
      rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 287) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 286) (fun s => s.RIP = (place___libc_realloc.pc code 286)) (andR64Imm32Effect (place___libc_realloc.pc code 286) 8 0xfffff000)
      [.gpr 8] [] [.reg 8, .flags, .rip] :=
    ((andR64Imm32Effect_footprint (place___libc_realloc.pc code 286) 8 0xfffff000).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x81, 0xE0, 0x00, 0xF0, 0xFF, 0xFF]) f4
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm32_effect_step (place___libc_realloc.pc code 286) 0x49 0xe0 0xfffff000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm32_effect_exact (place___libc_realloc.pc code 286) 0x49 0xe0 0xfffff000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f4 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 287) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 287) (xorR32R32Effect (π.pc code 287) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 287) (fun s => s.RIP = (π.pc code 287)) (xorR32R32Effect (π.pc code 287) 2 2 2) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b76_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 287)
      [0x31, 0xD2] (o_b76_5 place___libc_realloc)
      rmap%[(0, 55), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 288) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 287) (fun s => s.RIP = (place___libc_realloc.pc code 287)) (xorR32R32Effect (place___libc_realloc.pc code 287) 2 2 2)
      [] [] [.reg 2, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place___libc_realloc.pc code 287) 2 2).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xD2]) f5
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step (place___libc_realloc.pc code 287) 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact (place___libc_realloc.pc code 287) 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f5 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 55), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 288) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 68 :=
  .letOp (n := 66) (.out (π.pc code 288) (andEaxImm32Effect (π.pc code 288) 0xfff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 67) (.exec (π.pc code 288) (fun s => s.RIP = (π.pc code 288)) (andEaxImm32Effect (π.pc code 288) 0xfff) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b76_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 288)
      [0x25, 0xFF, 0x0F, 0x00, 0x00] (o_b76_6 place___libc_realloc)
      rmap%[(0, 66), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 289) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 288) (fun s => s.RIP = (place___libc_realloc.pc code 288)) (andEaxImm32Effect (place___libc_realloc.pc code 288) 0xfff)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((andEaxImm32Effect_footprint (place___libc_realloc.pc code 288) 0xfff).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x25, 0xFF, 0x0F, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_model (and_eax_imm32_effect_step (place___libc_realloc.pc code 288) 0xfff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_eax_imm32_effect_exact (place___libc_realloc.pc code 288) 0xfff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f6 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 66), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 289) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 70 :=
  .letOp (n := 68) (.out (π.pc code 289) (orR64R64Effect (π.pc code 289) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8] []) (.reg (.gpr 0))) #v[66, 62]
    (.letOp (n := 69) (.exec (π.pc code 289) (fun s => s.RIP = (π.pc code 289)) (orR64R64Effect (π.pc code 289) 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[66, 62]
    (.nil))

theorem instr_b76_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 66), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 289)
      [0x4C, 0x09, 0xC0] (o_b76_7 place___libc_realloc)
      rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 290) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 289) (fun s => s.RIP = (place___libc_realloc.pc code 289)) (orR64R64Effect (place___libc_realloc.pc code 289) 0 8)
      [.gpr 0, .gpr 8] [] [.reg 0, .flags, .rip] :=
    ((orR64R64Effect_footprint (place___libc_realloc.pc code 289) 0 8).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x09, 0xC0]) f7
    (fun tsc pf => (StepEffectAt.of_model (or_r64_r64_effect_step (place___libc_realloc.pc code 289) 0x4c 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (or_r64_r64_effect_exact (place___libc_realloc.pc code 289) 0x4c 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f7 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 290) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 71 :=
  .letOp (n := 70) (.exec (π.pc code 290) (ForAllInputs (DataStorePre (π.pc code 290) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 290) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 290) 0 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[68, 5]
    (.nil)

theorem instr_b76_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 290)
      [0x48, 0x89, 0x45, 0x20] (o_b76_8 place___libc_realloc)
      rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 291) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 290) (ForAllInputs (DataStorePre (place___libc_realloc.pc code 290) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((place___libc_realloc.pc code 290) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place___libc_realloc.pc code 290) 0 (.base 5 (.d8 0x20)))
      [.gpr 0, .gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place___libc_realloc.pc code 290) 0 (.base 5 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x45, 0x20]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___libc_realloc.pc code 290) 0x48 (by kernel_decide) 0 (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___libc_realloc.pc code 290) 0x48 (by kernel_decide) 0 (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 70) (InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 291) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b76_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 291) (leaR64Effect (π.pc code 291) 5 (.sib 7 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7, .gpr 14] []) (.reg (.gpr 5))) #v[60, 14]
    (.letOp (n := 72) (.exec (π.pc code 291) (fun s => s.RIP = (π.pc code 291)) (leaR64Effect (π.pc code 291) 5 (.sib 7 (some 14) 0 .none)) (Reg.operands [.gpr 7, .gpr 14] [])) #v[60, 14]
    (.nil))

theorem instr_b76_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 291)
      [0x4A, 0x8D, 0x2C, 0x37] (o_b76_9 place___libc_realloc)
      rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 292) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 291) (fun s => s.RIP = (place___libc_realloc.pc code 291)) (leaR64Effect (place___libc_realloc.pc code 291) 5 (.sib 7 (some 14) 0 .none))
      [.gpr 7, .gpr 14] [] [.reg 5, .rip] :=
    ((leaR64Effect_footprint (place___libc_realloc.pc code 291) 5 (.sib 7 (some 14) 0 .none)).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4A, 0x8D, 0x2C, 0x37]) f9
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___libc_realloc.pc code 291) 0x4a (by kernel_decide) 5 (.sib 7 (some 14) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___libc_realloc.pc code 291) 0x4a (by kernel_decide) 5 (.sib 7 (some 14) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f9 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 292) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 292) (addR64R64Effect (π.pc code 292) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 15] []) (.reg (.gpr 7))) #v[60, 58]
    (.letOp (n := 74) (.exec (π.pc code 292) (fun s => s.RIP = (π.pc code 292)) (addR64R64Effect (π.pc code 292) 7 15) (Reg.operands [.gpr 7, .gpr 15] [])) #v[60, 58]
    (.nil))

theorem instr_b76_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 292)
      [0x4C, 0x01, 0xFF] (o_b76_10 place___libc_realloc)
      rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 293) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 292) (fun s => s.RIP = (place___libc_realloc.pc code 292)) (addR64R64Effect (place___libc_realloc.pc code 292) 7 15)
      [.gpr 7, .gpr 15] [] [.reg 7, .flags, .rip] :=
    ((addR64R64Effect_footprint (place___libc_realloc.pc code 292) 7 15).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x01, 0xFF]) f10
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step (place___libc_realloc.pc code 292) 0x4c 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact (place___libc_realloc.pc code 292) 0x4c 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f10 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 293) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 293) (subR64R64Effect (π.pc code 293) 15 14) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 14] []) (.reg (.gpr 15))) #v[58, 14]
    (.letOp (n := 76) (.exec (π.pc code 293) (fun s => s.RIP = (π.pc code 293)) (subR64R64Effect (π.pc code 293) 15 14) (Reg.operands [.gpr 15, .gpr 14] [])) #v[58, 14]
    (.nil))

theorem instr_b76_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 293)
      [0x4D, 0x29, 0xF7] (o_b76_11 place___libc_realloc)
      rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 294) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 293) (fun s => s.RIP = (place___libc_realloc.pc code 293)) (subR64R64Effect (place___libc_realloc.pc code 293) 15 14)
      [.gpr 15, .gpr 14] [] [.reg 15, .flags, .rip] :=
    ((subR64R64Effect_footprint (place___libc_realloc.pc code 293) 15 14).facts pre_rip)
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x29, 0xF7]) f11
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step (place___libc_realloc.pc code 293) 0x4d 0xf7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact (place___libc_realloc.pc code 293) 0x4d 0xf7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f11 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 294) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 77 78 :=
  .letOp (n := 77) (.exec (π.pc code 294) (ForAllInputs (DataStorePre (π.pc code 294) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 294) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 294) (.base 7 .none) 0x0) (Reg.operands [.gpr 7] [])) #v[73]
    (.nil)

theorem instr_b76_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) engineMachine cm blockCode rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 294)
      [0xC6, 0x07, 0x00] (o_b76_12 place___libc_realloc)
      rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 295) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 294) (ForAllInputs (DataStorePre (place___libc_realloc.pc code 294) (fun s => AddrMode.addr (.base 7 .none) s ((place___libc_realloc.pc code 294) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (place___libc_realloc.pc code 294) (.base 7 .none) 0x0)
      [.gpr 7] [] [.rip] :=
    ((movM8Imm8Effect_footprint (place___libc_realloc.pc code 294) (.base 7 .none) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC6, 0x07, 0x00]) f12
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data (place___libc_realloc.pc code 294) (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data (place___libc_realloc.pc code 294) (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 77) (InstrInsideOn.exec (n := 77) (ρ' := rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 295) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b76_13 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 78 81 :=
  .letOp (n := 78) (.out (π.pc code 295) (subR32R32Effect (π.pc code 295) 3 15 12) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 12] []) (.reg (.gpr 15))) #v[75, 12]
    (.letOp (n := 79) (.out (π.pc code 295) (subR32R32Effect (π.pc code 295) 3 15 12) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 12] []) (.flag .ZF)) #v[75, 12]
    (.letOp (n := 80) (.exec (π.pc code 295) (fun s => s.RIP = (π.pc code 295)) (subR32R32Effect (π.pc code 295) 3 15 12) (Reg.operands [.gpr 15, .gpr 12] [])) #v[75, 12]
    (.nil)))

theorem instr_b76_13 (cm blockCode : CodeMap) :
    InstrStepOn (n := 78) engineMachine cm blockCode rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 295)
      [0x45, 0x29, 0xE7] (o_b76_13 place___libc_realloc)
      rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 78), (19, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 296) := by
  have f13 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 295) (fun s => s.RIP = (place___libc_realloc.pc code 295)) (subR32R32Effect (place___libc_realloc.pc code 295) 3 15 12)
      [.gpr 15, .gpr 12] [] [.reg 15, .flags, .rip] :=
    ((subR32R32Effect_footprint (place___libc_realloc.pc code 295) 3 15 12).facts pre_rip)
  have r13 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x29, 0xE7]) f13
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_rex_effect_step (place___libc_realloc.pc code 295) 0x45 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_rex_effect_exact (place___libc_realloc.pc code 295) 0x45 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 78) (InstrInsideOn.out (n := 78) f13 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 79) f13 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 80) (ρ' := rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 78), (19, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 296) f13 r13 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b76 (_π : Placement) : Body LinuxUser.KernelData 81 :=
  .letOp (n := 81) (.pure (condOp 4)) #v[79]
    (.terminate (.condBr (Fin.last 81) ⟨.local 79, RegMap.args [(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 78), (19, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩ ⟨.local 77, RegMap.args [(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 78), (19, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩))

theorem last_b76 (cm blockCode : CodeMap) :
    InstrLast (n := 81) engineMachine cm blockCode (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 78), (19, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 296)
      [0x74, 0x1B] (t_b76 place___libc_realloc) := by
  have r14 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x1B])
    (fun _ => (jcc_rel8_effect_step (place___libc_realloc.pc code 296) 4 0x1b))
    (fun _ => (jcc_rel8_effect_exact (place___libc_realloc.pc code 296) 4 0x1b))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 81) r14 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___libc_realloc.blockAddr code 79) (fall := place___libc_realloc.blockAddr code 77) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b77_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 297) (movR32R32Effect (π.pc code 297) 3 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 297) (fun s => s.RIP = (π.pc code 297)) (movR32R32Effect (π.pc code 297) 3 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b77_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 77)) (place___libc_realloc.pc code 297)
      [0x44, 0x89, 0xF8] (o_b77_0 place___libc_realloc)
      rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 298) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 297) (fun s => s.RIP = (place___libc_realloc.pc code 297)) (movR32R32Effect (place___libc_realloc.pc code 297) 3 0 15)
      [.gpr 15] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (place___libc_realloc.pc code 297) 3 0 15).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xF8]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place___libc_realloc.pc code 297) 0x44 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place___libc_realloc.pc code 297) 0x44 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 298) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b77_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 298) (negR32Effect (π.pc code 298) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 298) (fun s => s.RIP = (π.pc code 298)) (negR32Effect (π.pc code 298) 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b77_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 298)
      [0xF7, 0xD8] (o_b77_1 place___libc_realloc)
      rmap%[(0, 57), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 299) := by
  have f1 := (spec_F7D8 (place___libc_realloc.pc code 298)).facts
  have r1 := (spec_F7D8 (place___libc_realloc.pc code 298)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 299) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b77_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 299) (cdqeEffect (π.pc code 299) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 299) (fun s => s.RIP = (π.pc code 299)) (cdqeEffect (π.pc code 299) 2) (Reg.operands [.gpr 0] [])) #v[57]
    (.nil))

theorem instr_b77_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 299)
      [0x48, 0x98] (o_b77_2 place___libc_realloc)
      rmap%[(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 300) := by
  have f2 := (spec_4898 (place___libc_realloc.pc code 299)).facts
  have r2 := (spec_4898 (place___libc_realloc.pc code 299)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 300) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b77_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 62 :=
  .letOp (n := 61) (.exec (π.pc code 300) (ForAllInputs (DataStorePre (π.pc code 300) (fun s => AddrMode.addr (.sib 7 (some 0) 0 .none) s ((π.pc code 300) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 300) (.sib 7 (some 0) 0 .none) 0x0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 59]
    (.nil)

theorem instr_b77_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 300)
      [0xC6, 0x04, 0x07, 0x00] (o_b77_3 place___libc_realloc)
      rmap%[(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 301) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 300) (ForAllInputs (DataStorePre (place___libc_realloc.pc code 300) (fun s => AddrMode.addr (.sib 7 (some 0) 0 .none) s ((place___libc_realloc.pc code 300) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (place___libc_realloc.pc code 300) (.sib 7 (some 0) 0 .none) 0x0)
      [.gpr 7, .gpr 0] [] [.rip] :=
    ((movM8Imm8Effect_footprint (place___libc_realloc.pc code 300) (.sib 7 (some 0) 0 .none) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC6, 0x04, 0x07, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data (place___libc_realloc.pc code 300) (.sib 7 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data (place___libc_realloc.pc code 300) (.sib 7 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 61) (InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 301) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b77_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 66 :=
  .letOp (n := 62) (.out (π.pc code 301) (cmpR32Imm8Effect (π.pc code 301) 4 15 0x4) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 63) (.out (π.pc code 301) (cmpR32Imm8Effect (π.pc code 301) 4 15 0x4) (EffectPart.reads (.flag .SF) [.gpr 15] []) (.flag .SF)) #v[15]
    (.letOp (n := 64) (.out (π.pc code 301) (cmpR32Imm8Effect (π.pc code 301) 4 15 0x4) (EffectPart.reads (.flag .OF) [.gpr 15] []) (.flag .OF)) #v[15]
    (.letOp (n := 65) (.exec (π.pc code 301) (fun s => s.RIP = (π.pc code 301)) (cmpR32Imm8Effect (π.pc code 301) 4 15 0x4) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))))

theorem instr_b77_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 301)
      [0x41, 0x83, 0xFF, 0x04] (o_b77_4 place___libc_realloc)
      rmap%[(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (19, 62), (20, 63), (21, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 302) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 301) (fun s => s.RIP = (place___libc_realloc.pc code 301)) (cmpR32Imm8Effect (place___libc_realloc.pc code 301) 4 15 0x4)
      [.gpr 15] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___libc_realloc.pc code 301) 4 15 0x4).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xFF, 0x04]) f4
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step (place___libc_realloc.pc code 301) 0x41 0xff 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact (place___libc_realloc.pc code 301) 0x41 0xff 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f4 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 63) f4 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 64) f4 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (19, 62), (20, 63), (21, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 302) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b77 (_π : Placement) : Body LinuxUser.KernelData 66 :=
  .letOp (n := 66) (.pure (condOp 15)) #v[62, 63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 58, RegMap.args [(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (19, 62), (20, 63), (21, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 78, RegMap.args [(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (19, 62), (20, 63), (21, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩))

theorem last_b77 (cm blockCode : CodeMap) :
    InstrLast (n := 66) engineMachine cm blockCode (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) rmap%[(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (19, 62), (20, 63), (21, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 302)
      [0x0F, 0x8F, 0xBB, 0xFE, 0xFF, 0xFF] (t_b77 place___libc_realloc) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8F, 0xBB, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___libc_realloc.pc code 302) 15 0xfffffebb))
    (fun _ => (jcc_rel32_effect_exact (place___libc_realloc.pc code 302) 15 0xfffffebb))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 66) r5 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___libc_realloc.blockAddr code 58) (fall := place___libc_realloc.blockAddr code 78) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b78_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 303) (movR32R32Effect (π.pc code 303) 3 2 15) (EffectPart.reads (.reg (.gpr 2)) [.gpr 15] []) (.reg (.gpr 2))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 303) (fun s => s.RIP = (π.pc code 303)) (movR32R32Effect (π.pc code 303) 3 2 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b78_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 78)) (place___libc_realloc.pc code 303)
      [0x44, 0x89, 0xFA] (o_b78_0 place___libc_realloc)
      rmap%[(1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 304) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 303) (fun s => s.RIP = (place___libc_realloc.pc code 303)) (movR32R32Effect (place___libc_realloc.pc code 303) 3 2 15)
      [.gpr 15] [] [.reg 2, .rip] :=
    ((movR32R32Effect_footprint (place___libc_realloc.pc code 303) 3 2 15).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xFA]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place___libc_realloc.pc code 303) 0x44 0xfa (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place___libc_realloc.pc code 303) 0x44 0xfa (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 304) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b78 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 304) (shlR32Effect (π.pc code 304) 3 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 304) (fun s => s.RIP = (π.pc code 304)) (shlR32Effect (π.pc code 304) 3 2 5) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.terminate (.br ⟨.local 79, RegMap.args [(1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))

theorem last_b78 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) rmap%[(1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 304)
      [0xC1, 0xE2, 0x05] (t_b78 place___libc_realloc) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 304) (fun s => s.RIP = (place___libc_realloc.pc code 304)) (shlR32Effect (place___libc_realloc.pc code 304) 3 2 5)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    ((shlR32Effect_footprint (place___libc_realloc.pc code 304) 3 2 5).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC1, 0xE2, 0x05]) f1
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_imm8_effect_step (place___libc_realloc.pc code 304) 0xe2 0x5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r32_imm8_effect_exact (place___libc_realloc.pc code 304) 0xe2 0x5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___libc_realloc.pc code 305)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 59) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b79_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 305) (movzxR32M8Effect (π.pc code 305) 4 0 (.base 5 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 305) (ForAllInputs (DataLoadPre (π.pc code 305) (fun s => AddrMode.addr (.base 5 (.d8 0xfd)) s ((π.pc code 305) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 305) 4 0 (.base 5 (.d8 0xfd))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b79_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 79)) (place___libc_realloc.pc code 305)
      [0x0F, 0xB6, 0x45, 0xFD] (o_b79_0 place___libc_realloc)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 306) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 305) (ForAllInputs (DataLoadPre (place___libc_realloc.pc code 305) (fun s => AddrMode.addr (.base 5 (.d8 0xfd)) s ((place___libc_realloc.pc code 305) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (place___libc_realloc.pc code 305) 4 0 (.base 5 (.d8 0xfd)))
      [.gpr 5] [] [.reg 0, .rip] :=
    ((movzxR32M8Effect_footprint (place___libc_realloc.pc code 305) 4 0 (.base 5 (.d8 0xfd))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB6, 0x45, 0xFD]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_effect_step_data (place___libc_realloc.pc code 305) 0 (.base 5 (.d8 0xfd)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_effect_exact_data (place___libc_realloc.pc code 305) 0 (.base 5 (.d8 0xfd)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 306) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b79_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 306) (andR32Imm8Effect (π.pc code 306) 3 0 0x1f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 306) (fun s => s.RIP = (π.pc code 306)) (andR32Imm8Effect (π.pc code 306) 3 0 0x1f) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b79_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 306)
      [0x83, 0xE0, 0x1F] (o_b79_1 place___libc_realloc)
      rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 307) := by
  have f1 := (spec_83E01F (place___libc_realloc.pc code 306)).facts
  have r1 := (spec_83E01F (place___libc_realloc.pc code 306)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 307) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b79_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 307) (addR32R32Effect (π.pc code 307) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 2]
    (.letOp (n := 60) (.exec (π.pc code 307) (fun s => s.RIP = (π.pc code 307)) (addR32R32Effect (π.pc code 307) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 2]
    (.nil))

theorem instr_b79_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 307)
      [0x01, 0xD0] (o_b79_2 place___libc_realloc)
      rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 308) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 307) (fun s => s.RIP = (place___libc_realloc.pc code 307)) (addR32R32Effect (place___libc_realloc.pc code 307) 2 0 2)
      [.gpr 0, .gpr 2] [] [.reg 0, .flags, .rip] :=
    ((addR32R32Effect_footprint (place___libc_realloc.pc code 307) 2 0 2).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x01, 0xD0]) f2
    (fun tsc pf => (StepEffectAt.of_model (add_r32_r32_effect_step (place___libc_realloc.pc code 307) 0xd0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_r32_effect_exact (place___libc_realloc.pc code 307) 0xd0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 308) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b79_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 62 :=
  .letOp (n := 61) (.exec (π.pc code 308) (ForAllInputs (DataStorePre (π.pc code 308) (fun s => AddrMode.addr (.base 5 (.d8 0xfd)) s ((π.pc code 308) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 308) 3 0 (.base 5 (.d8 0xfd))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[59, 5]
    (.nil)

theorem instr_b79_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 308)
      [0x88, 0x45, 0xFD] (o_b79_3 place___libc_realloc)
      rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 309) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 308) (ForAllInputs (DataStorePre (place___libc_realloc.pc code 308) (fun s => AddrMode.addr (.base 5 (.d8 0xfd)) s ((place___libc_realloc.pc code 308) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (place___libc_realloc.pc code 308) 3 0 (.base 5 (.d8 0xfd)))
      [.gpr 0, .gpr 5] [] [.rip] :=
    ((movM8R8Effect_footprint (place___libc_realloc.pc code 308) 3 0 (.base 5 (.d8 0xfd))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x88, 0x45, 0xFD]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_r8_effect_step_data (place___libc_realloc.pc code 308) 0 (by kernel_decide) (.base 5 (.d8 0xfd)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_r8_effect_exact_data (place___libc_realloc.pc code 308) 0 (by kernel_decide) (.base 5 (.d8 0xfd)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 61) (InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 309) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b79 (_π : Placement) : Body LinuxUser.KernelData 62 :=
  .terminate (.br ⟨.local 49, RegMap.args [(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩)

theorem last_b79 (cm blockCode : CodeMap) :
    InstrLast (n := 62) engineMachine cm blockCode (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 309)
      [0xE9, 0x32, 0xFE, 0xFF, 0xFF] (t_b79 place___libc_realloc) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x32, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___libc_realloc.pc code 309) 0xfffffe32 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___libc_realloc.pc code 309) 0xfffffe32 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 62) r4 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___libc_realloc.blockAddr code 49) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b80_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 310) (movzxR32M8Effect (π.pc code 310) 4 1 (.base 3 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 310) (ForAllInputs (DataLoadPre (π.pc code 310) (fun s => AddrMode.addr (.base 3 (.d8 0xfd)) s ((π.pc code 310) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 310) 4 1 (.base 3 (.d8 0xfd))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b80_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 80)) (place___libc_realloc.pc code 310)
      [0x0F, 0xB6, 0x4B, 0xFD] (o_b80_0 place___libc_realloc)
      rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 311) := by
  have f0 := (spec_0FB64BFD (place___libc_realloc.pc code 310)).facts
  have r0 := (spec_0FB64BFD (place___libc_realloc.pc code 310)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 311) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b80_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 311) (movR32R32Effect (π.pc code 311) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 311) (fun s => s.RIP = (π.pc code 311)) (movR32R32Effect (π.pc code 311) 2 2 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.nil))

theorem instr_b80_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 311)
      [0x89, 0xCA] (o_b80_1 place___libc_realloc)
      rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 312) := by
  have f1 := (spec_89CA (place___libc_realloc.pc code 311)).facts
  have r1 := (spec_89CA (place___libc_realloc.pc code 311)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 312) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b80_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 312) (andR32Imm8Effect (π.pc code 312) 3 2 0x1f) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 312) (fun s => s.RIP = (π.pc code 312)) (andR32Imm8Effect (π.pc code 312) 3 2 0x1f) (Reg.operands [.gpr 2] [])) #v[57]
    (.nil))

theorem instr_b80_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 312)
      [0x83, 0xE2, 0x1F] (o_b80_2 place___libc_realloc)
      rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 313) := by
  have f2 := (spec_83E21F (place___libc_realloc.pc code 312)).facts
  have r2 := (spec_83E21F (place___libc_realloc.pc code 312)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 313) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b80_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 313) (testM8Imm8Effect (π.pc code 313) 4 (.base 5 (.d8 0x20)) 0x1f) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 62) (.exec (π.pc code 313) (ForAllInputs (DataLoadPre (π.pc code 313) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 313) + BitVec.ofNat 64 4)) 1)) (testM8Imm8Effect (π.pc code 313) 4 (.base 5 (.d8 0x20)) 0x1f) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b80_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 313)
      [0xF6, 0x45, 0x20, 0x1F] (o_b80_3 place___libc_realloc)
      rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 314) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___libc_realloc.pc code 313) (ForAllInputs (DataLoadPre (place___libc_realloc.pc code 313) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((place___libc_realloc.pc code 313) + BitVec.ofNat 64 4)) 1)) (testM8Imm8Effect (place___libc_realloc.pc code 313) 4 (.base 5 (.d8 0x20)) 0x1f)
      [.gpr 5] [] [.flags, .rip] :=
    ((testM8Imm8Effect_footprint (place___libc_realloc.pc code 313) 4 (.base 5 (.d8 0x20)) 0x1f).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF6, 0x45, 0x20, 0x1F]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (test_m8_imm8_effect_step_data (place___libc_realloc.pc code 313) (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1f)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (test_m8_imm8_effect_exact_data (place___libc_realloc.pc code 313) (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1f)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___libc_realloc.pc code 314) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b80 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 30, RegMap.args [(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 81, RegMap.args [(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))

theorem last_b80 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___libc_realloc.pc code 314)
      [0x0F, 0x84, 0x10, 0xFD, 0xFF, 0xFF] (t_b80 place___libc_realloc) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x10, 0xFD, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___libc_realloc.pc code 314) 4 0xfffffd10))
    (fun _ => (jcc_rel32_effect_exact (place___libc_realloc.pc code 314) 4 0xfffffd10))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 63) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___libc_realloc.blockAddr code 30) (fall := place___libc_realloc.blockAddr code 81) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b81 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 60, RegMap.args (entryMap (live 81)) 55⟩)

theorem last_b81 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) (entryMap (live 81)) (place___libc_realloc.pc code 315)
      [0xE9, 0xA7, 0xFE, 0xFF, 0xFF] (t_b81 place___libc_realloc) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xA7, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___libc_realloc.pc code 315) 0xfffffea7 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___libc_realloc.pc code 315) 0xfffffea7 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___libc_realloc.blockAddr code 60) (by kernel_rfl) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__libc_realloc
