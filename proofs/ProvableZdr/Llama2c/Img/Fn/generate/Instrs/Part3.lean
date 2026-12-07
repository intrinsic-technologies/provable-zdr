/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.generate
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comiss
import X86Proofs.Lift.Generated.Footprints.Cvtsi2sd
import X86Proofs.Lift.Generated.Footprints.Divsd
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Maxss
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movaps
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Ucomiss
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.generate

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_83F801 (p : BitVec 64) :
    EngineSpec p [0x83, 0xF8, 0x01] (fun s => s.RIP = p) (cmpR32Imm8Effect p 3 0 0x1)
      [.gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF8, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step p 0xf8 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact p 0xf8 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32Imm8Effect_footprint p 3 0 0x1).facts pre_rip)

private theorem spec_488D742440 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8D, 0x74, 0x24, 0x40] (fun s => s.RIP = p) (leaR64Effect p 6 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x74, 0x24, 0x40]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step p 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact p 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR64Effect_footprint p 6 (.sib 4 none 0 (.d8 0x40))).facts pre_rip)

private theorem spec_31FF (p : BitVec 64) :
    EngineSpec p [0x31, 0xFF] (fun s => s.RIP = p) (xorR32R32Effect p 2 7 7)
      [] [] [.reg 7, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xff (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xff (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 7).facts pre_rip)

private theorem spec_488B742448 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x74, 0x24, 0x48] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s (p + BitVec.ofNat 64 5)) 8)) (movR64M64Effect p 6 (.sib 4 none 0 (.d8 0x48)))
      [.gpr 4] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x74, 0x24, 0x48]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 6 (.sib 4 none 0 (.d8 0x48))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_48B8DB34B6D782DE1B43 (p : BitVec 64) :
    EngineSpec p [0x48, 0xB8, 0xDB, 0x34, 0xB6, 0xD7, 0x82, 0xDE, 0x1B, 0x43] (fun s => s.RIP = p) (movR64Imm64Effect p 0 0x431bde82d7b634db)
      [] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xB8, 0xDB, 0x34, 0xB6, 0xD7, 0x82, 0xDE, 0x1B, 0x43]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm64_effect_step p 0x48 0xb8 (by kernel_decide) (by kernel_decide) 0x431bde82d7b634db) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm64_effect_exact p 0x48 0xb8 (by kernel_decide) (by kernel_decide) 0x431bde82d7b634db) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64Imm64Effect_footprint p 0 0x431bde82d7b634db).facts pre_rip)

private theorem spec_48F7EE (p : BitVec 64) :
    EngineSpec p [0x48, 0xF7, 0xEE] (fun s => s.RIP = p) (imulR64Effect p 6)
      [.gpr 6, .gpr 0] [] [.reg 0, .reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xF7, 0xEE]) ?f
    (fun tsc pf => (StepEffectAt.of_model (imul_r64_effect_step p 0x48 0xee (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r64_effect_exact p 0x48 0xee (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((imulR64Effect_footprint p 6).facts pre_rip)

private theorem spec_48C1FE3F (p : BitVec 64) :
    EngineSpec p [0x48, 0xC1, 0xFE, 0x3F] (fun s => s.RIP = p) (sarR64Effect p 4 6 63)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC1, 0xFE, 0x3F]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sar_r64_imm8_effect_step p 0x48 0xfe 0x3f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sar_r64_imm8_effect_exact p 0x48 0xfe 0x3f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((sarR64Effect_footprint p 4 6 63).facts pre_rip)

private theorem spec_48C1FA12 (p : BitVec 64) :
    EngineSpec p [0x48, 0xC1, 0xFA, 0x12] (fun s => s.RIP = p) (sarR64Effect p 4 2 18)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC1, 0xFA, 0x12]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sar_r64_imm8_effect_step p 0x48 0xfa 0x12 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sar_r64_imm8_effect_exact p 0x48 0xfa 0x12 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((sarR64Effect_footprint p 4 2 18).facts pre_rip)

private theorem spec_4829F2 (p : BitVec 64) :
    EngineSpec p [0x48, 0x29, 0xF2] (fun s => s.RIP = p) (subR64R64Effect p 2 6)
      [.gpr 2, .gpr 6] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x29, 0xF2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step p 0x48 0xf2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact p 0x48 0xf2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64R64Effect_footprint p 2 6).facts pre_rip)

private theorem spec_488D4301 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8D, 0x43, 0x01] (fun s => s.RIP = p) (leaR64Effect p 0 (.base 3 (.d8 0x1)))
      [.gpr 3] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x43, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step p 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact p 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR64Effect_footprint p 0 (.base 3 (.d8 0x1))).facts pre_rip)

private theorem spec_4839442418 (p : BitVec 64) :
    EngineSpec p [0x48, 0x39, 0x44, 0x24, 0x18] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (p + BitVec.ofNat 64 5)) 8)) (cmpMREffect p 5 64 0 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0x44, 0x24, 0x18]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m64_r64_effect_step_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpMREffect64_footprint p 5 0 (.sib 4 none 0 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_31C0 (p : BitVec 64) :
    EngineSpec p [0x31, 0xC0] (fun s => s.RIP = p) (xorR32R32Effect p 2 0 0)
      [] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 0).facts pre_rip)

private theorem spec_4531FF (p : BitVec 64) :
    EngineSpec p [0x45, 0x31, 0xFF] (fun s => s.RIP = p) (xorR32R32Effect p 3 15 15)
      [] [] [.reg 15, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step p 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact p 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 3 15).facts pre_rip)

private theorem spec_BF0A000000 (p : BitVec 64) :
    EngineSpec p [0xBF, 0x0A, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 7 0xa)
      [] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBF, 0x0A, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xbf (by kernel_decide) 0xa) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xbf (by kernel_decide) 0xa) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 7 0xa).facts pre_rip)

noncomputable def t_b40 (π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.out (π.pc code 160) (callEffect (fun _ => (π.sym "sscanf")) (π.pc code 161)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 160) (ForAllInputs (DataPushPre (π.pc code 160))) (callEffect (fun _ => (π.sym "sscanf")) (π.pc code 161)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 161⟩) #v[]
    (.terminate (.call ⟨.fn "sscanf", RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 41, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))

theorem last_b40 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_generate ctx (ir place_generate)) rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 160)
      [0xE8, 0xF9, 0x3B, 0x00, 0x00] (t_b40 place_generate) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 160) (ForAllInputs (DataPushPre (place_generate.pc code 160))) (callEffect (fun _ => (place_generate.sym "sscanf")) (place_generate.pc code 161))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_generate.pc code 160) (place_generate.sym "sscanf") (place_generate.pc code 161)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xF9, 0x3B, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_generate.pc code 160) 0x3bf9 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_generate.pc code 160) 0x3bf9 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 63) (InstrLastInside.out (n := 63) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 64) (ρ' := rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.sym "sscanf") f4 r4 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 65) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b41_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 161) (cmpR32Imm8Effect (π.pc code 161) 3 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 161) (fun s => s.RIP = (π.pc code 161)) (cmpR32Imm8Effect (π.pc code 161) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b41_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 41)) (place_generate.pc code 161)
      [0x83, 0xF8, 0x01] (o_b41_0 place_generate)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 162) := by
  have f0 := (spec_83F801 (place_generate.pc code 161)).facts
  have r0 := (spec_83F801 (place_generate.pc code 161)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 162) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b41 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 42, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b41 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_generate ctx (ir place_generate)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 162)
      [0x0F, 0x85, 0x57, 0xFE, 0xFF, 0xFF] (t_b41 place_generate) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x57, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_generate.pc code 162) 5 0xfffffe57))
    (fun _ => (jcc_rel32_effect_exact (place_generate.pc code 162) 5 0xfffffe57))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_generate.blockAddr code 14) (fall := place_generate.blockAddr code 42) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b42_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 163) (movzxR32M8Effect (π.pc code 163) 5 0 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 163) (ForAllInputs (DataLoadPre (π.pc code 163) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 163) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 163) 5 0 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b42_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 42)) (place_generate.pc code 163)
      [0x0F, 0xB6, 0x44, 0x24, 0x40] (o_b42_0 place_generate)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 164) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 163) (ForAllInputs (DataLoadPre (place_generate.pc code 163) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((place_generate.pc code 163) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (place_generate.pc code 163) 5 0 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 0, .rip] :=
    ((movzxR32M8Effect_footprint (place_generate.pc code 163) 5 0 (.sib 4 none 0 (.d8 0x40))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB6, 0x44, 0x24, 0x40]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_effect_step_data (place_generate.pc code 163) 0 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_effect_exact_data (place_generate.pc code 163) 0 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 164) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b42_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 164) (addR32R32Effect (π.pc code 164) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 164) (fun s => s.RIP = (π.pc code 164)) (addR32R32Effect (π.pc code 164) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.nil))

theorem instr_b42_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 164)
      [0x01, 0xC0] (o_b42_1 place_generate)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 165) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 164) (fun s => s.RIP = (place_generate.pc code 164)) (addR32R32Effect (place_generate.pc code 164) 2 0 0)
      [.gpr 0, .gpr 0] [] [.reg 0, .flags, .rip] :=
    ((addR32R32Effect_footprint (place_generate.pc code 164) 2 0 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x01, 0xC0]) f1
    (fun tsc pf => (StepEffectAt.of_model (add_r32_r32_effect_step (place_generate.pc code 164) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_r32_effect_exact (place_generate.pc code 164) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 165) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b42_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 165) (cdqeEffect (π.pc code 165) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (cdqeEffect (π.pc code 165) 2) (Reg.operands [.gpr 0] [])) #v[57]
    (.nil))

theorem instr_b42_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 165)
      [0x48, 0x98] (o_b42_2 place_generate)
      rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 166) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 165) (fun s => s.RIP = (place_generate.pc code 165)) (cdqeEffect (place_generate.pc code 165) 2)
      [.gpr 0] [] [.reg 0, .rip] :=
    ((cdqeEffect_footprint (place_generate.pc code 165) 2).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x98]) f2
    (fun tsc pf => (StepEffectAt.of_model (cdqe_effect_step (place_generate.pc code 165) 0x48 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cdqe_effect_exact (place_generate.pc code 165) 0x48 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 166) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b42_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 166) (leaR64Effect (π.pc code 166) 12 (.sib 13 (some 0) 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 13, .gpr 0] []) (.reg (.gpr 12))) #v[13, 59]
    (.letOp (n := 62) (.exec (π.pc code 166) (fun s => s.RIP = (π.pc code 166)) (leaR64Effect (π.pc code 166) 12 (.sib 13 (some 0) 0 (.d8 0x20))) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 59]
    (.nil))

theorem instr_b42_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 166)
      [0x4D, 0x8D, 0x64, 0x05, 0x20] (o_b42_3 place_generate)
      rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 167) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 166) (fun s => s.RIP = (place_generate.pc code 166)) (leaR64Effect (place_generate.pc code 166) 12 (.sib 13 (some 0) 0 (.d8 0x20)))
      [.gpr 13, .gpr 0] [] [.reg 12, .rip] :=
    ((leaR64Effect_footprint (place_generate.pc code 166) 12 (.sib 13 (some 0) 0 (.d8 0x20))).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x8D, 0x64, 0x05, 0x20]) f3
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_generate.pc code 166) 0x4d (by kernel_decide) 4 (.sib 13 (some 0) 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_generate.pc code 166) 0x4d (by kernel_decide) 4 (.sib 13 (some 0) 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 167) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b42 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .terminate (.br ⟨.local 14, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)

theorem last_b42 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_generate ctx (ir place_generate)) rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 167)
      [0xE9, 0x44, 0xFE, 0xFF, 0xFF] (t_b42 place_generate) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x44, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_generate.pc code 167) 0xfffffe44 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_generate.pc code 167) 0xfffffe44 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 63) r4 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_generate.blockAddr code 14) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b43_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 168) (leaR64Effect (π.pc code 168) 6 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (leaR64Effect (π.pc code 168) 6 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b43_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 43)) (place_generate.pc code 168)
      [0x48, 0x8D, 0x74, 0x24, 0x40] (o_b43_0 place_generate)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 169) := by
  have f0 := (spec_488D742440 (place_generate.pc code 168)).facts
  have r0 := (spec_488D742440 (place_generate.pc code 168)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 169) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b43_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 169) (xorR32R32Effect (π.pc code 169) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 169) (fun s => s.RIP = (π.pc code 169)) (xorR32R32Effect (π.pc code 169) 2 7 7) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b43_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 169)
      [0x31, 0xFF] (o_b43_1 place_generate)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 170) := by
  have f1 := (spec_31FF (place_generate.pc code 169)).facts
  have r1 := (spec_31FF (place_generate.pc code 169)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 170) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b43 (π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.out (π.pc code 170) (callEffect (fun _ => (π.sym "__clock_gettime")) (π.pc code 171)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 170) (ForAllInputs (DataPushPre (π.pc code 170))) (callEffect (fun _ => (π.sym "__clock_gettime")) (π.pc code 171)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 171⟩) #v[]
    (.terminate (.call ⟨.fn "__clock_gettime", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 44, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))

theorem last_b43 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_generate ctx (ir place_generate)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 170)
      [0xE8, 0xFA, 0x72, 0x00, 0x00] (t_b43 place_generate) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 170) (ForAllInputs (DataPushPre (place_generate.pc code 170))) (callEffect (fun _ => (place_generate.sym "__clock_gettime")) (place_generate.pc code 171))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_generate.pc code 170) (place_generate.sym "__clock_gettime") (place_generate.pc code 171)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xFA, 0x72, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_generate.pc code 170) 0x72fa (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_generate.pc code 170) 0x72fa (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 59) (InstrLastInside.out (n := 59) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.sym "__clock_gettime") f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 61) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b44_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 171) (movR64M64Effect (π.pc code 171) 6 (.sib 4 none 0 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 171) (ForAllInputs (DataLoadPre (π.pc code 171) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 171) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 171) 6 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b44_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 44)) (place_generate.pc code 171)
      [0x48, 0x8B, 0x74, 0x24, 0x48] (o_b44_0 place_generate)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 172) := by
  have f0 := (spec_488B742448 (place_generate.pc code 171)).facts
  have r0 := (spec_488B742448 (place_generate.pc code 171)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 172) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b44_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 172) (movR64Imm64Effect (π.pc code 172) 0 0x431bde82d7b634db) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 172) (fun s => s.RIP = (π.pc code 172)) (movR64Imm64Effect (π.pc code 172) 0 0x431bde82d7b634db) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b44_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 172)
      [0x48, 0xB8, 0xDB, 0x34, 0xB6, 0xD7, 0x82, 0xDE, 0x1B, 0x43] (o_b44_1 place_generate)
      rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 173) := by
  have f1 := (spec_48B8DB34B6D782DE1B43 (place_generate.pc code 172)).facts
  have r1 := (spec_48B8DB34B6D782DE1B43 (place_generate.pc code 172)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 173) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b44_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 173) (imulR64M64Imm32Effect (π.pc code 173) 9 12 (.sib 4 none 0 (.d8 0x40)) 0x3e8) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 173) (ForAllInputs (DataLoadPre (π.pc code 173) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 173) + BitVec.ofNat 64 9)) 8)) (imulR64M64Imm32Effect (π.pc code 173) 9 12 (.sib 4 none 0 (.d8 0x40)) 0x3e8) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b44_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 173)
      [0x4C, 0x69, 0x64, 0x24, 0x40, 0xE8, 0x03, 0x00, 0x00] (o_b44_2 place_generate)
      rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 174) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 173) (ForAllInputs (DataLoadPre (place_generate.pc code 173) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((place_generate.pc code 173) + BitVec.ofNat 64 9)) 8)) (imulR64M64Imm32Effect (place_generate.pc code 173) 9 12 (.sib 4 none 0 (.d8 0x40)) 0x3e8)
      [.gpr 4] [] [.reg 12, .flags, .rip] :=
    ((imulR64M64Imm32Effect_footprint (place_generate.pc code 173) 9 12 (.sib 4 none 0 (.d8 0x40)) 0x3e8).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x69, 0x64, 0x24, 0x40, 0xE8, 0x03, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (imul_r64_m64_imm32_effect_step_data (place_generate.pc code 173) 0x4c (by kernel_decide) 4 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x3e8)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (imul_r64_m64_imm32_effect_exact_data (place_generate.pc code 173) 0x4c (by kernel_decide) 4 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x3e8)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 174) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b44_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 174) (imulR64Effect (π.pc code 174) 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6, .gpr 0] []) (.reg (.gpr 2))) #v[55, 57]
    (.letOp (n := 62) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (imulR64Effect (π.pc code 174) 6) (Reg.operands [.gpr 6, .gpr 0] [])) #v[55, 57]
    (.nil))

theorem instr_b44_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 174)
      [0x48, 0xF7, 0xEE] (o_b44_3 place_generate)
      rmap%[(1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 175) := by
  have f3 := (spec_48F7EE (place_generate.pc code 174)).facts
  have r3 := (spec_48F7EE (place_generate.pc code 174)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 175) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b44_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 175) (sarR64Effect (π.pc code 175) 4 6 63) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 175) (fun s => s.RIP = (π.pc code 175)) (sarR64Effect (π.pc code 175) 4 6 63) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.nil))

theorem instr_b44_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 175)
      [0x48, 0xC1, 0xFE, 0x3F] (o_b44_4 place_generate)
      rmap%[(1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 176) := by
  have f4 := (spec_48C1FE3F (place_generate.pc code 175)).facts
  have r4 := (spec_48C1FE3F (place_generate.pc code 175)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 176) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b44_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 176) (sarR64Effect (π.pc code 176) 4 2 18) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 176) (fun s => s.RIP = (π.pc code 176)) (sarR64Effect (π.pc code 176) 4 2 18) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.nil))

theorem instr_b44_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 176)
      [0x48, 0xC1, 0xFA, 0x12] (o_b44_5 place_generate)
      rmap%[(1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 177) := by
  have f5 := (spec_48C1FA12 (place_generate.pc code 176)).facts
  have r5 := (spec_48C1FA12 (place_generate.pc code 176)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 177) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b44_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 177) (subR64R64Effect (π.pc code 177) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 6] []) (.reg (.gpr 2))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 177) (fun s => s.RIP = (π.pc code 177)) (subR64R64Effect (π.pc code 177) 2 6) (Reg.operands [.gpr 2, .gpr 6] [])) #v[65, 63]
    (.nil))

theorem instr_b44_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 177)
      [0x48, 0x29, 0xF2] (o_b44_6 place_generate)
      rmap%[(1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 178) := by
  have f6 := (spec_4829F2 (place_generate.pc code 177)).facts
  have r6 := (spec_4829F2 (place_generate.pc code 177)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 178) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b44_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 178) (leaR64Effect (π.pc code 178) 0 (.sib 12 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12, .gpr 2] []) (.reg (.gpr 0))) #v[59, 67]
    (.letOp (n := 70) (.exec (π.pc code 178) (fun s => s.RIP = (π.pc code 178)) (leaR64Effect (π.pc code 178) 0 (.sib 12 (some 2) 0 .none)) (Reg.operands [.gpr 12, .gpr 2] [])) #v[59, 67]
    (.nil))

theorem instr_b44_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 178)
      [0x49, 0x8D, 0x04, 0x14] (o_b44_7 place_generate)
      rmap%[(0, 69), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 179) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 178) (fun s => s.RIP = (place_generate.pc code 178)) (leaR64Effect (place_generate.pc code 178) 0 (.sib 12 (some 2) 0 .none))
      [.gpr 12, .gpr 2] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place_generate.pc code 178) 0 (.sib 12 (some 2) 0 .none)).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x8D, 0x04, 0x14]) f7
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_generate.pc code 178) 0x49 (by kernel_decide) 0 (.sib 12 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_generate.pc code 178) 0x49 (by kernel_decide) 0 (.sib 12 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 69), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 179) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b44_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 72 :=
  .letOp (n := 71) (.exec (π.pc code 179) (ForAllInputs (DataStorePre (π.pc code 179) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 179) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 179) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 0, .gpr 4] [])) #v[69, 4]
    (.nil)

theorem instr_b44_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 69), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 179)
      [0x48, 0x89, 0x04, 0x24] (o_b44_8 place_generate)
      rmap%[(0, 69), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 180) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 179) (ForAllInputs (DataStorePre (place_generate.pc code 179) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place_generate.pc code 179) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_generate.pc code 179) 0 (.sib 4 none 0 .none))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_generate.pc code 179) 0 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x04, 0x24]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_generate.pc code 179) 0x48 (by kernel_decide) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_generate.pc code 179) 0x48 (by kernel_decide) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 71) (InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 69), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 180) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b44_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 74 :=
  .letOp (n := 72) (.out (π.pc code 180) (leaR64Effect (π.pc code 180) 0 (.base 3 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 73) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (leaR64Effect (π.pc code 180) 0 (.base 3 (.d8 0x1))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b44_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 69), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 180)
      [0x48, 0x8D, 0x43, 0x01] (o_b44_9 place_generate)
      rmap%[(0, 72), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 181) := by
  have f9 := (spec_488D4301 (place_generate.pc code 180)).facts
  have r9 := (spec_488D4301 (place_generate.pc code 180)).run cm blockCode
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f9 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 72), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 181) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b44_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 74 76 :=
  .letOp (n := 74) (.out (π.pc code 181) (cmpMREffect (π.pc code 181) 5 64 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 4] []) (.flag .ZF)) #v[72, 4]
    (.letOp (n := 75) (.exec (π.pc code 181) (ForAllInputs (DataLoadPre (π.pc code 181) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 181) + BitVec.ofNat 64 5)) 8)) (cmpMREffect (π.pc code 181) 5 64 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[72, 4]
    (.nil))

theorem instr_b44_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 74) engineMachine cm blockCode rmap%[(0, 72), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 181)
      [0x48, 0x39, 0x44, 0x24, 0x18] (o_b44_10 place_generate)
      rmap%[(0, 72), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (19, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 182) := by
  have f10 := (spec_4839442418 (place_generate.pc code 181)).facts
  have r10 := (spec_4839442418 (place_generate.pc code 181)).run cm blockCode
  refine InstrStepOn.ofInside (n := 74) (InstrInsideOn.out (n := 74) f10 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 75) (ρ' := rmap%[(0, 72), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (19, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 182) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b44 (_π : Placement) : Body LinuxUser.KernelData 76 :=
  .letOp (n := 76) (.pure (condOp 5)) #v[74]
    (.terminate (.condBr (Fin.last 76) ⟨.local 22, RegMap.args [(0, 72), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (19, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩ ⟨.local 45, RegMap.args [(0, 72), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (19, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩))

theorem last_b44 (cm blockCode : CodeMap) :
    InstrLast (n := 76) engineMachine cm blockCode (ReachedV engineMachine cm code place_generate ctx (ir place_generate)) rmap%[(0, 72), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (19, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 182)
      [0x0F, 0x85, 0x4C, 0xFE, 0xFF, 0xFF] (t_b44 place_generate) := by
  have r11 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x4C, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_generate.pc code 182) 5 0xfffffe4c))
    (fun _ => (jcc_rel32_effect_exact (place_generate.pc code 182) 5 0xfffffe4c))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 76) r11 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_generate.blockAddr code 22) (fall := place_generate.blockAddr code 45) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b45 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 32, RegMap.args (entryMap (live 45)) 55⟩)

theorem last_b45 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_generate ctx (ir place_generate)) (entryMap (live 45)) (place_generate.pc code 183)
      [0xE9, 0xDA, 0xFE, 0xFF, 0xFF] (t_b45 place_generate) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xDA, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_generate.pc code 183) 0xfffffeda (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_generate.pc code 183) 0xfffffeda (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_generate.blockAddr code 32) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b46_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 184) (movR64M64Effect (π.pc code 184) 7 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 184) (ForAllInputs (DataLoadPre (π.pc code 184) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 184) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 184) 7 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b46_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 46)) (place_generate.pc code 184)
      [0x48, 0x8B, 0x7C, 0x24, 0x28] (o_b46_0 place_generate)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 185) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 184) (ForAllInputs (DataLoadPre (place_generate.pc code 184) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((place_generate.pc code 184) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_generate.pc code 184) 7 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 4] [] [.reg 7, .rip] :=
    ((movR64M64Effect_footprint (place_generate.pc code 184) 7 (.sib 4 none 0 (.d8 0x28))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x7C, 0x24, 0x28]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_generate.pc code 184) 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_generate.pc code 184) 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 185) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b46 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 185) (callEffect (fun _ => (π.sym "sample.part.0")) (π.pc code 186)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 185) (ForAllInputs (DataPushPre (π.pc code 185))) (callEffect (fun _ => (π.sym "sample.part.0")) (π.pc code 186)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 186⟩) #v[]
    (.terminate (.call ⟨.fn "sample.part.0", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 47, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))

theorem last_b46 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_generate ctx (ir place_generate)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 185)
      [0xE8, 0x36, 0xF8, 0xFF, 0xFF] (t_b46 place_generate) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 185) (ForAllInputs (DataPushPre (place_generate.pc code 185))) (callEffect (fun _ => (place_generate.sym "sample.part.0")) (place_generate.pc code 186))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_generate.pc code 185) (place_generate.sym "sample.part.0") (place_generate.pc code 186)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x36, 0xF8, 0xFF, 0xFF]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_generate.pc code 185) 0xfffff836 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_generate.pc code 185) 0xfffff836 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.sym "sample.part.0") f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 59) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b47_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 186) (movR32R32Effect (π.pc code 186) 3 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0] []) (.reg (.gpr 15))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (movR32R32Effect (π.pc code 186) 3 15 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b47_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 47)) (place_generate.pc code 186)
      [0x41, 0x89, 0xC7] (o_b47_0 place_generate)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 187) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 186) (fun s => s.RIP = (place_generate.pc code 186)) (movR32R32Effect (place_generate.pc code 186) 3 15 0)
      [.gpr 0] [] [.reg 15, .rip] :=
    ((movR32R32Effect_footprint (place_generate.pc code 186) 3 15 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xC7]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_generate.pc code 186) 0x41 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_generate.pc code 186) 0x41 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 187) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b47 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b47 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_generate ctx (ir place_generate)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 187)
      [0xE9, 0x90, 0xFD, 0xFF, 0xFF] (t_b47 place_generate) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x90, 0xFD, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_generate.pc code 187) 0xfffffd90 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_generate.pc code 187) 0xfffffd90 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_generate.blockAddr code 8) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b48_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 188) (xorR32R32Effect (π.pc code 188) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 188) (fun s => s.RIP = (π.pc code 188)) (xorR32R32Effect (π.pc code 188) 2 0 0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b48_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 48)) (place_generate.pc code 188)
      [0x31, 0xC0] (o_b48_0 place_generate)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 189) := by
  have f0 := (spec_31C0 (place_generate.pc code 188)).facts
  have r0 := (spec_31C0 (place_generate.pc code 188)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 189) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b48_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 189) (xorR32R32Effect (π.pc code 189) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (xorR32R32Effect (π.pc code 189) 3 15 15) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b48_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 189)
      [0x45, 0x31, 0xFF] (o_b48_1 place_generate)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 190) := by
  have f1 := (spec_4531FF (place_generate.pc code 189)).facts
  have r1 := (spec_4531FF (place_generate.pc code 189)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 190) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b48 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 10, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b48 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_generate ctx (ir place_generate)) rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 190)
      [0xE9, 0x91, 0xFD, 0xFF, 0xFF] (t_b48 place_generate) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x91, 0xFD, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_generate.pc code 190) 0xfffffd91 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_generate.pc code 190) 0xfffffd91 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_generate.blockAddr code 10) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b49_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 191) (movR32Imm32Effect (π.pc code 191) 5 7 0xa) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 191) (fun s => s.RIP = (π.pc code 191)) (movR32Imm32Effect (π.pc code 191) 5 7 0xa) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b49_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 49)) (place_generate.pc code 191)
      [0xBF, 0x0A, 0x00, 0x00, 0x00] (o_b49_0 place_generate)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 192) := by
  have f0 := (spec_BF0A000000 (place_generate.pc code 191)).facts
  have r0 := (spec_BF0A000000 (place_generate.pc code 191)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 192) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b49 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 192) (callEffect (fun _ => (π.sym "putchar")) (π.pc code 193)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 192) (ForAllInputs (DataPushPre (π.pc code 192))) (callEffect (fun _ => (π.sym "putchar")) (π.pc code 193)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 193⟩) #v[]
    (.terminate (.call ⟨.fn "putchar", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 50, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))

theorem last_b49 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_generate ctx (ir place_generate)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 192)
      [0xE8, 0x68, 0x3A, 0x00, 0x00] (t_b49 place_generate) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 192) (ForAllInputs (DataPushPre (place_generate.pc code 192))) (callEffect (fun _ => (place_generate.sym "putchar")) (place_generate.pc code 193))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_generate.pc code 192) (place_generate.sym "putchar") (place_generate.pc code 193)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x68, 0x3A, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_generate.pc code 192) 0x3a68 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_generate.pc code 192) 0x3a68 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.sym "putchar") f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 59) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def t_b50 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 37, RegMap.args (entryMap (live 50)) 55⟩)

theorem last_b50 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_generate ctx (ir place_generate)) (entryMap (live 50)) (place_generate.pc code 193)
      [0xE9, 0x1C, 0xFF, 0xFF, 0xFF] (t_b50 place_generate) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x1C, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_generate.pc code 193) 0xffffff1c (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_generate.pc code 193) 0xffffff1c (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_generate.blockAddr code 37) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b51_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 194) (movR32Imm32Effect (π.pc code 194) 5 7 0x4131a0) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 194) (fun s => s.RIP = (π.pc code 194)) (movR32Imm32Effect (π.pc code 194) 5 7 0x4131a0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b51_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 51)) (place_generate.pc code 194)
      [0xBF, 0xA0, 0x31, 0x41, 0x00] (o_b51_0 place_generate)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 195) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 194) (fun s => s.RIP = (place_generate.pc code 194)) (movR32Imm32Effect (place_generate.pc code 194) 5 7 0x4131a0)
      [] [] [.reg 7, .rip] :=
    ((movR32Imm32Effect_footprint (place_generate.pc code 194) 5 7 0x4131a0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBF, 0xA0, 0x31, 0x41, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_generate.pc code 194) 0xbf (by kernel_decide) 0x4131a0) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_generate.pc code 194) 0xbf (by kernel_decide) 0x4131a0) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 195) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b51_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 195) (movR32Imm32Effect (π.pc code 195) 5 2 0x35) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 195) (fun s => s.RIP = (π.pc code 195)) (movR32Imm32Effect (π.pc code 195) 5 2 0x35) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b51_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 195)
      [0xBA, 0x35, 0x00, 0x00, 0x00] (o_b51_1 place_generate)
      rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 196) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 195) (fun s => s.RIP = (place_generate.pc code 195)) (movR32Imm32Effect (place_generate.pc code 195) 5 2 0x35)
      [] [] [.reg 2, .rip] :=
    ((movR32Imm32Effect_footprint (place_generate.pc code 195) 5 2 0x35).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBA, 0x35, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_generate.pc code 195) 0xba (by kernel_decide) 0x35) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_generate.pc code 195) 0xba (by kernel_decide) 0x35) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 196) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b51_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 196) (movR32Imm32Effect (π.pc code 196) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 196) (fun s => s.RIP = (π.pc code 196)) (movR32Imm32Effect (π.pc code 196) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b51_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 196)
      [0xBE, 0x01, 0x00, 0x00, 0x00] (o_b51_2 place_generate)
      rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 197) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 196) (fun s => s.RIP = (place_generate.pc code 196)) (movR32Imm32Effect (place_generate.pc code 196) 5 6 0x1)
      [] [] [.reg 6, .rip] :=
    ((movR32Imm32Effect_footprint (place_generate.pc code 196) 5 6 0x1).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBE, 0x01, 0x00, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_generate.pc code 196) 0xbe (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_generate.pc code 196) 0xbe (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 197) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b51_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 197) (movR64M64Effect (π.pc code 197) 1 (.rip (π.rel32 code 18))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 197) (ForAllInputs (DataLoadPre (π.pc code 197) (fun s => AddrMode.addr (.rip (π.rel32 code 18)) s ((π.pc code 197) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 197) 1 (.rip (π.rel32 code 18))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b51_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 197)
      [0x48, 0x8B, 0x0D, 0x39, 0x1B, 0x01, 0x00] (o_b51_3 place_generate)
      rmap%[(0, 0), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 198) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 197) (ForAllInputs (DataLoadPre (place_generate.pc code 197) (fun s => AddrMode.addr (.rip (place_generate.rel32 code 18)) s ((place_generate.pc code 197) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place_generate.pc code 197) 1 (.rip (place_generate.rel32 code 18)))
      [] [] [.reg 1, .rip] :=
    ((movR64M64Effect_footprint (place_generate.pc code 197) 1 (.rip (place_generate.rel32 code 18))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x0D, 0x39, 0x1B, 0x01, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_generate.pc code 197) 0x48 (by kernel_decide) 1 (.rip (place_generate.rel32 code 18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_generate.pc code 197) 0x48 (by kernel_decide) 1 (.rip (place_generate.rel32 code 18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 198) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b51 (π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.out (π.pc code 198) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 199)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 198) (ForAllInputs (DataPushPre (π.pc code 198))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 199)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 199⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 61), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 52, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))

theorem last_b51 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_generate ctx (ir place_generate)) rmap%[(0, 0), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 198)
      [0xE8, 0x4E, 0x38, 0x00, 0x00] (t_b51 place_generate) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 198) (ForAllInputs (DataPushPre (place_generate.pc code 198))) (callEffect (fun _ => (place_generate.sym "fwrite")) (place_generate.pc code 199))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_generate.pc code 198) (place_generate.sym "fwrite") (place_generate.pc code 199)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x4E, 0x38, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_generate.pc code 198) 0x384e (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_generate.pc code 198) 0x384e (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 63) (InstrLastInside.out (n := 63) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 61), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.sym "fwrite") f4 r4 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 65) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b52_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 199) (movR32Imm32Effect (π.pc code 199) 5 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 199) (fun s => s.RIP = (π.pc code 199)) (movR32Imm32Effect (π.pc code 199) 5 7 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b52_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 52)) (place_generate.pc code 199)
      [0xBF, 0x01, 0x00, 0x00, 0x00] (o_b52_0 place_generate)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 200) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 199) (fun s => s.RIP = (place_generate.pc code 199)) (movR32Imm32Effect (place_generate.pc code 199) 5 7 0x1)
      [] [] [.reg 7, .rip] :=
    ((movR32Imm32Effect_footprint (place_generate.pc code 199) 5 7 0x1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBF, 0x01, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_generate.pc code 199) 0xbf (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_generate.pc code 199) 0xbf (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.pc code 200) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b52 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 200) (callEffect (fun _ => (π.sym "exit")) (π.pc code 201)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 200) (ForAllInputs (DataPushPre (π.pc code 200))) (callEffect (fun _ => (π.sym "exit")) (π.pc code 201)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 201⟩) #v[]
    (.terminate (.call ⟨.fn "exit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 53, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))

theorem last_b52 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_generate ctx (ir place_generate)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_generate.pc code 200)
      [0xE8, 0xAA, 0xBB, 0xFF, 0xFF] (t_b52 place_generate) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_generate.pc code 200) (ForAllInputs (DataPushPre (place_generate.pc code 200))) (callEffect (fun _ => (place_generate.sym "exit")) (place_generate.pc code 201))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_generate.pc code 200) (place_generate.sym "exit") (place_generate.pc code 201)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xAA, 0xBB, 0xFF, 0xFF]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_generate.pc code 200) 0xffffbbaa (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_generate.pc code 200) 0xffffbbaa (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_generate.sym "exit") f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 59) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def t_b53 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 201)

theorem last_b53 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_generate ctx (ir place_generate)) (entryMap (live 53)) (place_generate.pc code 201)
      [0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (t_b53 place_generate) :=
  InstrLast.cut

end ProvableZdr.Llama2c.Img.Fn.generate
