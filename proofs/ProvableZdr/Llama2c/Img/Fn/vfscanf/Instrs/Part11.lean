/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import LinuxUserProofs.Lift.X87
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Jmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.vfscanf

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_488B0424 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x04, 0x24] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 .none) s (p + BitVec.ofNat 64 4)) 8)) (movR64M64Effect p 0 (.sib 4 none 0 .none))
      [.gpr 4] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x04, 0x24]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 0 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_498B4708 (p : BitVec 64) :
    EngineSpec p [0x49, 0x8B, 0x47, 0x08] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s (p + BitVec.ofNat 64 4)) 8)) (movR64M64Effect p 0 (.base 15 (.d8 0x8)))
      [.gpr 15] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x8B, 0x47, 0x08]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x49 (by kernel_decide) 0 (.base 15 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x49 (by kernel_decide) 0 (.base 15 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 0 (.base 15 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_492B4758 (p : BitVec 64) :
    EngineSpec p [0x49, 0x2B, 0x47, 0x58] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s (p + BitVec.ofNat 64 4)) 8)) (subR64M64Effect p 0 (.base 15 (.d8 0x58)))
      [.gpr 0, .gpr 15] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x2B, 0x47, 0x58]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (sub_r64_m64_effect_step_data p 0x49 (by kernel_decide) 0 (.base 15 (.d8 0x58)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (sub_r64_m64_effect_exact_data p 0x49 (by kernel_decide) 0 (.base 15 (.d8 0x58)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64M64Effect_footprint p 0 (.base 15 (.d8 0x58))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_490387C8000000 (p : BitVec 64) :
    EngineSpec p [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s (p + BitVec.ofNat 64 7)) 8)) (addR64M64Effect p 0 (.base 15 (.d32 0xc8)))
      [.gpr 0, .gpr 15] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (add_r64_m64_effect_step_data p 0x49 (by kernel_decide) 0 (.base 15 (.d32 0xc8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (add_r64_m64_effect_exact_data p 0x49 (by kernel_decide) 0 (.base 15 (.d32 0xc8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64M64Effect_footprint p 0 (.base 15 (.d32 0xc8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4901C5 (p : BitVec 64) :
    EngineSpec p [0x49, 0x01, 0xC5] (fun s => s.RIP = p) (addR64R64Effect p 13 0)
      [.gpr 13, .gpr 0] [] [.reg 13, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x01, 0xC5]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step p 0x49 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact p 0x49 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64R64Effect_footprint p 13 0).facts pre_rip)

private theorem spec_48833C2400 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0x3C, 0x24, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 .none) s (p + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect p 5 64 (.sib 4 none 0 .none) 0x0)
      [.gpr 4] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0x3C, 0x24, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m64_imm8_effect_step_data p 0x48 (by kernel_decide) (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m64_imm8_effect_exact_data p 0x48 (by kernel_decide) (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpMImm8Effect64_footprint p 5 (.sib 4 none 0 .none) 0x0).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_85ED (p : BitVec 64) :
    EngineSpec p [0x85, 0xED] (fun s => s.RIP = p) (testR32R32Effect p 2 5 5)
      [.gpr 5, .gpr 5] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xED]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xed (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xed (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 5 5).facts pre_rip)

private theorem spec_B8FFFFFFFF (p : BitVec 64) :
    EngineSpec p [0xB8, 0xFF, 0xFF, 0xFF, 0xFF] (fun s => s.RIP = p) (movR32Imm32Effect p 5 0 0xffffffff)
      [] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0xFF, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xb8 (by kernel_decide) 0xffffffff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xb8 (by kernel_decide) 0xffffffff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 0 0xffffffff).facts pre_rip)

private theorem spec_0F44E8 (p : BitVec 64) :
    EngineSpec p [0x0F, 0x44, 0xE8] (fun s => s.RIP = p) (atFlags (condHolds 4) (cmovR32R32Effect p 3 5 0))
      [.gpr 5, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF] [.reg 5, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x44, 0xE8]) ?f
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step p 4 0xe8 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact p 4 0xe8 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmovR32R32Effect_footprint p 3 5 0 4).facts pre_rip)

private theorem spec_48C744241800000000 (p : BitVec 64) :
    EngineSpec p [0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (p + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect p (.sib 4 none 0 (.d8 0x18)) 0x0)
      [.gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data p 0x48 (by kernel_decide) (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data p 0x48 (by kernel_decide) (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64Imm32Effect_footprint p (.sib 4 none 0 (.d8 0x18)) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_83CDFF (p : BitVec 64) :
    EngineSpec p [0x83, 0xCD, 0xFF] (fun s => s.RIP = p) (orR32Imm8Effect p 3 5 0xff)
      [.gpr 5] [] [.reg 5, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xCD, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (or_r32_imm8_effect_step p 0xcd 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (or_r32_imm8_effect_exact p 0xcd 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((orR32Imm8Effect_footprint p 3 5 0xff).facts pre_rip)

private theorem spec_4C89FF (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0xFF] (fun s => s.RIP = p) (movR64R64Effect p 7 15)
      [.gpr 15] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4c 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4c 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 15).facts pre_rip)

private theorem spec_31D2 (p : BitVec 64) :
    EngineSpec p [0x31, 0xD2] (fun s => s.RIP = p) (xorR32R32Effect p 2 2 2)
      [] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xD2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 2).facts pre_rip)

private theorem spec_48C7C1FFFFFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0xC7, 0xC1, 0xFF, 0xFF, 0xFF, 0xFF] (fun s => s.RIP = p) (movR64Imm32Effect p 1 0xffffffff)
      [] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC7, 0xC1, 0xFF, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step p 0x48 0xc1 (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact p 0x48 0xc1 (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64Imm32Effect_footprint p 1 0xffffffff).facts pre_rip)

private theorem spec_4889C2 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xC2] (fun s => s.RIP = p) (movR64R64Effect p 2 0)
      [.gpr 0] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xC2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xc2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xc2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 2 0).facts pre_rip)

private theorem spec_31F6 (p : BitVec 64) :
    EngineSpec p [0x31, 0xF6] (fun s => s.RIP = p) (xorR32R32Effect p 2 6 6)
      [] [] [.reg 6, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xF6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xf6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xf6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 6).facts pre_rip)

noncomputable def t_b263 (π : Placement) : Body LinuxUser.KernelData 56 :=
  cutBlock (π.pc code 800)

theorem last_b263 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(4, 4)] (place_vfscanf.pc code 800)
      [0xD9, 0x18] (t_b263 place_vfscanf) :=
  InstrLast.cut

noncomputable def o_b264_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 801) (movR64M64Effect (π.pc code 801) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 801) (ForAllInputs (DataLoadPre (π.pc code 801) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 801) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 801) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b264_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 264)) (place_vfscanf.pc code 801)
      [0x48, 0x8B, 0x04, 0x24] (o_b264_0 place_vfscanf)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 802) := by
  have f0 := (spec_488B0424 (place_vfscanf.pc code 801)).facts
  have r0 := (spec_488B0424 (place_vfscanf.pc code 801)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 802) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b264_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 60 :=
  .letOp (n := 57) (.out (π.pc code 802) (fstp64Effect (π.pc code 802) 2 (.base 0 .none)) (EffectPart.reads (.reg (.ftw)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 0] []) (.reg (.ftw))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 55]
    (.letOp (n := 58) (.out (π.pc code 802) (fstp64Effect (π.pc code 802) 2 (.base 0 .none)) (EffectPart.reads (.reg (.fsw)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 0] []) (.reg (.fsw))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 55]
    (.letOp (n := 59) (.exec (π.pc code 802) (X87Guard true (ForAllInputs (DataStorePre (π.pc code 802) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 802) + BitVec.ofNat 64 2)) 8))) (fstp64Effect (π.pc code 802) 2 (.base 0 .none)) (Reg.operands [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 0] [])) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 55]
    (.nil)))

theorem instr_b264_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 802)
      [0xDD, 0x18] (o_b264_1 place_vfscanf)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 803) := by
  have x1 : EngineSpec (place_vfscanf.pc code 802) [0xDD, 0x18] (X87Guard true (ForAllInputs (DataStorePre (place_vfscanf.pc code 802) (fun s => AddrMode.addr (.base 0 .none) s ((place_vfscanf.pc code 802) + BitVec.ofNat 64 2)) 8))) (fstp64Effect (place_vfscanf.pc code 802) 2 (.base 0 .none))
      [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 0] [] [.ftw, .fsw, .fcc, .fpuPtr, .rip] :=
    (fstp64EngineSpec (place_vfscanf.pc code 802) [] (.base 0 .none) (by decide) (X87Prefixes.legacy (.base 0 .none) rfl rfl) rfl (by decide) (by decide) (by decide))
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) x1.facts (.reg (.ftw)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) x1.facts (.reg (.fsw)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 803) x1.facts (x1.run cm blockCode) (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b264_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 803) (movR64M64Effect (π.pc code 803) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 61) (.exec (π.pc code 803) (ForAllInputs (DataLoadPre (π.pc code 803) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 803) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 803) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b264_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 803)
      [0x49, 0x8B, 0x47, 0x08] (o_b264_2 place_vfscanf)
      rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 804) := by
  have f2 := (spec_498B4708 (place_vfscanf.pc code 803)).facts
  have r2 := (spec_498B4708 (place_vfscanf.pc code 803)).run cm blockCode
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 804) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b264_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 804) (subR64M64Effect (π.pc code 804) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[60, 15]
    (.letOp (n := 63) (.exec (π.pc code 804) (ForAllInputs (DataLoadPre (π.pc code 804) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 804) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 804) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[60, 15]
    (.nil))

theorem instr_b264_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 804)
      [0x49, 0x2B, 0x47, 0x58] (o_b264_3 place_vfscanf)
      rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 805) := by
  have f3 := (spec_492B4758 (place_vfscanf.pc code 804)).facts
  have r3 := (spec_492B4758 (place_vfscanf.pc code 804)).run cm blockCode
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 805) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b264_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 805) (addR64M64Effect (π.pc code 805) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[62, 15]
    (.letOp (n := 65) (.exec (π.pc code 805) (ForAllInputs (DataLoadPre (π.pc code 805) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 805) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 805) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[62, 15]
    (.nil))

theorem instr_b264_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 805)
      [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b264_4 place_vfscanf)
      rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 806) := by
  have f4 := (spec_490387C8000000 (place_vfscanf.pc code 805)).facts
  have r4 := (spec_490387C8000000 (place_vfscanf.pc code 805)).run cm blockCode
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 806) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b264 (_π : Placement) : Body LinuxUser.KernelData 66 :=
  .terminate (.br ⟨.local 262, RegMap.args [(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)] 66⟩)

theorem last_b264 (cm blockCode : CodeMap) :
    InstrLast (n := 66) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 806)
      [0xEB, 0xC4] (t_b264 place_vfscanf) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xC4])
    (fun hl => (jmp_rel8_effect_step_data (place_vfscanf.pc code 806) 0xc4 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_vfscanf.pc code 806) 0xc4 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 66) r5 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_vfscanf.blockAddr code 262) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b265_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 807) (ForAllInputs (DataLoadPre (π.pc code 807) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 807) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 807) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b265_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 265)) (place_vfscanf.pc code 807)
      [0x48, 0x8B, 0x04, 0x24] (o_b265_0 place_vfscanf)
      rmap%[(4, 4)] (place_vfscanf.pc code 808) := by
  have f0 := (spec_488B0424 (place_vfscanf.pc code 807)).facts
  have r0 := (spec_488B0424 (place_vfscanf.pc code 807)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(4, 4)]) (p' := place_vfscanf.pc code 808) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b265 (π : Placement) : Body LinuxUser.KernelData 56 :=
  cutBlock (π.pc code 808)

theorem last_b265 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(4, 4)] (place_vfscanf.pc code 808)
      [0xDB, 0x38] (t_b265 place_vfscanf) :=
  InstrLast.cut

noncomputable def t_b266 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 809)

theorem last_b266 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) (entryMap (live 266)) (place_vfscanf.pc code 809)
      [0xDD, 0xD8] (t_b266 place_vfscanf) :=
  InstrLast.cut

noncomputable def o_b267_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 810) (addR64R64Effect (π.pc code 810) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 0]
    (.letOp (n := 56) (.exec (π.pc code 810) (fun s => s.RIP = (π.pc code 810)) (addR64R64Effect (π.pc code 810) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 0]
    (.nil))

theorem instr_b267_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 267)) (place_vfscanf.pc code 810)
      [0x49, 0x01, 0xC5] (o_b267_0 place_vfscanf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 811) := by
  have f0 := (spec_4901C5 (place_vfscanf.pc code 810)).facts
  have r0 := (spec_4901C5 (place_vfscanf.pc code 810)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 811) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b267 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b267 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 811)
      [0xE9, 0x68, 0xF4, 0xFF, 0xFF] (t_b267 place_vfscanf) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x68, 0xF4, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_vfscanf.pc code 811) 0xfffff468 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_vfscanf.pc code 811) 0xfffff468 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_vfscanf.blockAddr code 38) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b268_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 812) (movR64M64Effect (π.pc code 812) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 812) (ForAllInputs (DataLoadPre (π.pc code 812) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 812) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 812) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b268_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 268)) (place_vfscanf.pc code 812)
      [0x49, 0x8B, 0x47, 0x08] (o_b268_0 place_vfscanf)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 813) := by
  have f0 := (spec_498B4708 (place_vfscanf.pc code 812)).facts
  have r0 := (spec_498B4708 (place_vfscanf.pc code 812)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 813) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b268_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 813) (subR64M64Effect (π.pc code 813) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 813) (ForAllInputs (DataLoadPre (π.pc code 813) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 813) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 813) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.nil))

theorem instr_b268_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 813)
      [0x49, 0x2B, 0x47, 0x58] (o_b268_1 place_vfscanf)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 814) := by
  have f1 := (spec_492B4758 (place_vfscanf.pc code 813)).facts
  have r1 := (spec_492B4758 (place_vfscanf.pc code 813)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 814) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b268 (π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.out (π.pc code 814) (addR64M64Effect (π.pc code 814) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[57, 15]
    (.letOp (n := 60) (.exec (π.pc code 814) (ForAllInputs (DataLoadPre (π.pc code 814) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 814) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 814) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[57, 15]
    (.terminate (.br ⟨.local 269, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))

theorem last_b268 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 814)
      [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (t_b268 place_vfscanf) := by
  have f2 := (spec_490387C8000000 (place_vfscanf.pc code 814)).facts
  have r2 := (spec_490387C8000000 (place_vfscanf.pc code 814)).run cm blockCode
  refine InstrLast.ofInside (n := 59) (InstrLastInside.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_vfscanf.pc code 815)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 61) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b269_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 815) (addR64R64Effect (π.pc code 815) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 0]
    (.letOp (n := 56) (.exec (π.pc code 815) (fun s => s.RIP = (π.pc code 815)) (addR64R64Effect (π.pc code 815) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 0]
    (.nil))

theorem instr_b269_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 269)) (place_vfscanf.pc code 815)
      [0x49, 0x01, 0xC5] (o_b269_0 place_vfscanf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 816) := by
  have f0 := (spec_4901C5 (place_vfscanf.pc code 815)).facts
  have r0 := (spec_4901C5 (place_vfscanf.pc code 815)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 816) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b269_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 816) (cmpMImm8Effect (π.pc code 816) 5 64 (.sib 4 none 0 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 816) (ForAllInputs (DataLoadPre (π.pc code 816) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 816) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 816) 5 64 (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b269_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 816)
      [0x48, 0x83, 0x3C, 0x24, 0x00] (o_b269_1 place_vfscanf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 817) := by
  have f1 := (spec_48833C2400 (place_vfscanf.pc code 816)).facts
  have r1 := (spec_48833C2400 (place_vfscanf.pc code 816)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 817) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b269 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 270, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b269 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 817)
      [0x0F, 0x84, 0x4B, 0xF4, 0xFF, 0xFF] (t_b269 place_vfscanf) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x4B, 0xF4, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_vfscanf.pc code 817) 4 0xfffff44b))
    (fun _ => (jcc_rel32_effect_exact (place_vfscanf.pc code 817) 4 0xfffff44b))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_vfscanf.blockAddr code 38) (fall := place_vfscanf.blockAddr code 270) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b270 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 250, RegMap.args (entryMap (live 270)) 55⟩)

theorem last_b270 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) (entryMap (live 270)) (place_vfscanf.pc code 818)
      [0xE9, 0xCB, 0xFE, 0xFF, 0xFF] (t_b270 place_vfscanf) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xCB, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_vfscanf.pc code 818) 0xfffffecb (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_vfscanf.pc code 818) 0xfffffecb (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_vfscanf.blockAddr code 250) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b271_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 819) (testR32R32Effect (π.pc code 819) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 819) (fun s => s.RIP = (π.pc code 819)) (testR32R32Effect (π.pc code 819) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.nil))

theorem instr_b271_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 271)) (place_vfscanf.pc code 819)
      [0x85, 0xED] (o_b271_0 place_vfscanf)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 820) := by
  have f0 := (spec_85ED (place_vfscanf.pc code 819)).facts
  have r0 := (spec_85ED (place_vfscanf.pc code 819)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 820) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b271_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 820) (movR32Imm32Effect (π.pc code 820) 5 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 820) (fun s => s.RIP = (π.pc code 820)) (movR32Imm32Effect (π.pc code 820) 5 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b271_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 820)
      [0xB8, 0xFF, 0xFF, 0xFF, 0xFF] (o_b271_1 place_vfscanf)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 821) := by
  have f1 := (spec_B8FFFFFFFF (place_vfscanf.pc code 820)).facts
  have r1 := (spec_B8FFFFFFFF (place_vfscanf.pc code 820)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 821) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b271_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 821) (atFlags (condHolds 4) (cmovR32R32Effect (π.pc code 821) 3 5 0)) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 5))) #v[5, 57, 55]
    (.letOp (n := 60) (.exec (π.pc code 821) (fun s => s.RIP = (π.pc code 821)) (atFlags (condHolds 4) (cmovR32R32Effect (π.pc code 821) 3 5 0)) (Reg.operands [.gpr 5, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[5, 57, 55]
    (.nil))

theorem instr_b271_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 821)
      [0x0F, 0x44, 0xE8] (o_b271_2 place_vfscanf)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 822) := by
  have f2 := (spec_0F44E8 (place_vfscanf.pc code 821)).facts
  have r2 := (spec_0F44E8 (place_vfscanf.pc code 821)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 822) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b271 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .terminate (.br ⟨.local 22, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)

theorem last_b271 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 822)
      [0xE9, 0x5B, 0xF3, 0xFF, 0xFF] (t_b271 place_vfscanf) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x5B, 0xF3, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_vfscanf.pc code 822) 0xfffff35b (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_vfscanf.pc code 822) 0xfffff35b (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 61) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_vfscanf.blockAddr code 22) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b272_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 823) (ForAllInputs (DataStorePre (π.pc code 823) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 823) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 823) (.sib 4 none 0 (.d8 0x18)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b272_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 272)) (place_vfscanf.pc code 823)
      [0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00] (o_b272_0 place_vfscanf)
      rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 824) := by
  have f0 := (spec_48C744241800000000 (place_vfscanf.pc code 823)).facts
  have r0 := (spec_48C744241800000000 (place_vfscanf.pc code 823)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 824) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b272 (_π : Placement) : Body LinuxUser.KernelData 56 :=
  .terminate (.br ⟨.local 72, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩)

theorem last_b272 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 824)
      [0xE9, 0xA4, 0xF5, 0xFF, 0xFF] (t_b272 place_vfscanf) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xA4, 0xF5, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_vfscanf.pc code 824) 0xfffff5a4 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_vfscanf.pc code 824) 0xfffff5a4 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 56) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_vfscanf.blockAddr code 72) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b273_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 825) (orR32Imm8Effect (π.pc code 825) 3 5 0xff) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 825) (fun s => s.RIP = (π.pc code 825)) (orR32Imm8Effect (π.pc code 825) 3 5 0xff) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b273_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 273)) (place_vfscanf.pc code 825)
      [0x83, 0xCD, 0xFF] (o_b273_0 place_vfscanf)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 826) := by
  have f0 := (spec_83CDFF (place_vfscanf.pc code 825)).facts
  have r0 := (spec_83CDFF (place_vfscanf.pc code 825)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 826) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b273 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 196, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b273 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 826)
      [0xE9, 0xC2, 0xFB, 0xFF, 0xFF] (t_b273 place_vfscanf) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xC2, 0xFB, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_vfscanf.pc code 826) 0xfffffbc2 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_vfscanf.pc code 826) 0xfffffbc2 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_vfscanf.blockAddr code 196) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b274_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 827) (movR64R64Effect (π.pc code 827) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 827) (fun s => s.RIP = (π.pc code 827)) (movR64R64Effect (π.pc code 827) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b274_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 274)) (place_vfscanf.pc code 827)
      [0x4C, 0x89, 0xFF] (o_b274_0 place_vfscanf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 828) := by
  have f0 := (spec_4C89FF (place_vfscanf.pc code 827)).facts
  have r0 := (spec_4C89FF (place_vfscanf.pc code 827)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 828) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b274 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 828) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 829)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 828) (ForAllInputs (DataPushPre (π.pc code 828))) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 829)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 829⟩) #v[]
    (.terminate (.call ⟨.fn "__unlockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 275, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))

theorem last_b274 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 828)
      [0xE8, 0x67, 0xED, 0xFF, 0xFF] (t_b274 place_vfscanf) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_vfscanf.pc code 828) (ForAllInputs (DataPushPre (place_vfscanf.pc code 828))) (callEffect (fun _ => (place_vfscanf.sym "__unlockfile")) (place_vfscanf.pc code 829))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_vfscanf.pc code 828) (place_vfscanf.sym "__unlockfile") (place_vfscanf.pc code 829)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x67, 0xED, 0xFF, 0xFF]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_vfscanf.pc code 828) 0xffffed67 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_vfscanf.pc code 828) 0xffffed67 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.sym "__unlockfile") f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 59) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def t_b275 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 23, RegMap.args (entryMap (live 275)) 55⟩)

theorem last_b275 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) (entryMap (live 275)) (place_vfscanf.pc code 829)
      [0xE9, 0x44, 0xF3, 0xFF, 0xFF] (t_b275 place_vfscanf) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x44, 0xF3, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_vfscanf.pc code 829) 0xfffff344 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_vfscanf.pc code 829) 0xfffff344 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_vfscanf.blockAddr code 23) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b276_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 830) (movR32Imm32Effect (π.pc code 830) 5 6 0x8) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 830) (fun s => s.RIP = (π.pc code 830)) (movR32Imm32Effect (π.pc code 830) 5 6 0x8) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b276_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 276)) (place_vfscanf.pc code 830)
      [0xBE, 0x08, 0x00, 0x00, 0x00] (o_b276_0 place_vfscanf)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 831) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_vfscanf.pc code 830) (fun s => s.RIP = (place_vfscanf.pc code 830)) (movR32Imm32Effect (place_vfscanf.pc code 830) 5 6 0x8)
      [] [] [.reg 6, .rip] :=
    ((movR32Imm32Effect_footprint (place_vfscanf.pc code 830) 5 6 0x8).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBE, 0x08, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_vfscanf.pc code 830) 0xbe (by kernel_decide) 0x8) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_vfscanf.pc code 830) 0xbe (by kernel_decide) 0x8) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 831) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b276 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 278, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b276 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 831)
      [0xEB, 0x05] (t_b276 place_vfscanf) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x05])
    (fun hl => (jmp_rel8_effect_step_data (place_vfscanf.pc code 831) 0x5 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_vfscanf.pc code 831) 0x5 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_vfscanf.blockAddr code 278) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b277 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 832) (movR32Imm32Effect (π.pc code 832) 5 6 0xa) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 832) (fun s => s.RIP = (π.pc code 832)) (movR32Imm32Effect (π.pc code 832) 5 6 0xa) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 278, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

theorem last_b277 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) (entryMap (live 277)) (place_vfscanf.pc code 832)
      [0xBE, 0x0A, 0x00, 0x00, 0x00] (t_b277 place_vfscanf) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_vfscanf.pc code 832) (fun s => s.RIP = (place_vfscanf.pc code 832)) (movR32Imm32Effect (place_vfscanf.pc code 832) 5 6 0xa)
      [] [] [.reg 6, .rip] :=
    ((movR32Imm32Effect_footprint (place_vfscanf.pc code 832) 5 6 0xa).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBE, 0x0A, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_vfscanf.pc code 832) 0xbe (by kernel_decide) 0xa) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_vfscanf.pc code 832) 0xbe (by kernel_decide) 0xa) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_vfscanf.pc code 833)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b278_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 833) (xorR32R32Effect (π.pc code 833) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 833) (fun s => s.RIP = (π.pc code 833)) (xorR32R32Effect (π.pc code 833) 2 2 2) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b278_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 278)) (place_vfscanf.pc code 833)
      [0x31, 0xD2] (o_b278_0 place_vfscanf)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 834) := by
  have f0 := (spec_31D2 (place_vfscanf.pc code 833)).facts
  have r0 := (spec_31D2 (place_vfscanf.pc code 833)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 834) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b278_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 834) (movR64Imm32Effect (π.pc code 834) 1 0xffffffff) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 834) (fun s => s.RIP = (π.pc code 834)) (movR64Imm32Effect (π.pc code 834) 1 0xffffffff) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b278_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 834)
      [0x48, 0xC7, 0xC1, 0xFF, 0xFF, 0xFF, 0xFF] (o_b278_1 place_vfscanf)
      rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 835) := by
  have f1 := (spec_48C7C1FFFFFFFF (place_vfscanf.pc code 834)).facts
  have r1 := (spec_48C7C1FFFFFFFF (place_vfscanf.pc code 834)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 835) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b278_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 835) (movR64R64Effect (π.pc code 835) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 835) (fun s => s.RIP = (π.pc code 835)) (movR64R64Effect (π.pc code 835) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b278_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 835)
      [0x4C, 0x89, 0xFF] (o_b278_2 place_vfscanf)
      rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 836) := by
  have f2 := (spec_4C89FF (place_vfscanf.pc code 835)).facts
  have r2 := (spec_4C89FF (place_vfscanf.pc code 835)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 836) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b278 (π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.out (π.pc code 836) (callEffect (fun _ => (π.sym "__intscan")) (π.pc code 837)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 836) (ForAllInputs (DataPushPre (π.pc code 836))) (callEffect (fun _ => (π.sym "__intscan")) (π.pc code 837)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 837⟩) #v[]
    (.terminate (.call ⟨.fn "__intscan", RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 61), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 279, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))

theorem last_b278 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 836)
      [0xE8, 0x6E, 0x09, 0x00, 0x00] (t_b278 place_vfscanf) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_vfscanf.pc code 836) (ForAllInputs (DataPushPre (place_vfscanf.pc code 836))) (callEffect (fun _ => (place_vfscanf.sym "__intscan")) (place_vfscanf.pc code 837))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_vfscanf.pc code 836) (place_vfscanf.sym "__intscan") (place_vfscanf.pc code 837)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x6E, 0x09, 0x00, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_vfscanf.pc code 836) 0x96e (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_vfscanf.pc code 836) 0x96e (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 61) (InstrLastInside.out (n := 61) f3 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 61), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.sym "__intscan") f3 r3 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 63) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b279_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 837) (movR64R64Effect (π.pc code 837) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 837) (fun s => s.RIP = (π.pc code 837)) (movR64R64Effect (π.pc code 837) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b279_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 279)) (place_vfscanf.pc code 837)
      [0x48, 0x89, 0xC2] (o_b279_0 place_vfscanf)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 838) := by
  have f0 := (spec_4889C2 (place_vfscanf.pc code 837)).facts
  have r0 := (spec_4889C2 (place_vfscanf.pc code 837)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 838) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b279_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 838) (movR64M64Effect (π.pc code 838) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 838) (ForAllInputs (DataLoadPre (π.pc code 838) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 838) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 838) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b279_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 838)
      [0x49, 0x8B, 0x47, 0x08] (o_b279_1 place_vfscanf)
      rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 839) := by
  have f1 := (spec_498B4708 (place_vfscanf.pc code 838)).facts
  have r1 := (spec_498B4708 (place_vfscanf.pc code 838)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 839) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b279_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 839) (subR64M64Effect (π.pc code 839) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[57, 15]
    (.letOp (n := 60) (.exec (π.pc code 839) (ForAllInputs (DataLoadPre (π.pc code 839) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 839) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 839) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[57, 15]
    (.nil))

theorem instr_b279_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 839)
      [0x49, 0x2B, 0x47, 0x58] (o_b279_2 place_vfscanf)
      rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 840) := by
  have f2 := (spec_492B4758 (place_vfscanf.pc code 839)).facts
  have r2 := (spec_492B4758 (place_vfscanf.pc code 839)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 840) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b279_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 840) (addR64M64Effect (π.pc code 840) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[59, 15]
    (.letOp (n := 62) (.out (π.pc code 840) (addR64M64Effect (π.pc code 840) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[59, 15]
    (.letOp (n := 63) (.exec (π.pc code 840) (ForAllInputs (DataLoadPre (π.pc code 840) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 840) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 840) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[59, 15]
    (.nil)))

theorem instr_b279_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 840)
      [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b279_3 place_vfscanf)
      rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 841) := by
  have f3 := (spec_490387C8000000 (place_vfscanf.pc code 840)).facts
  have r3 := (spec_490387C8000000 (place_vfscanf.pc code 840)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 841) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b279 (_π : Placement) : Body LinuxUser.KernelData 64 :=
  .letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 74, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 280, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩))

theorem last_b279 (cm blockCode : CodeMap) :
    InstrLast (n := 64) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 841)
      [0x0F, 0x84, 0x68, 0xF5, 0xFF, 0xFF] (t_b279 place_vfscanf) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x68, 0xF5, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_vfscanf.pc code 841) 4 0xfffff568))
    (fun _ => (jcc_rel32_effect_exact (place_vfscanf.pc code 841) 4 0xfffff568))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 64) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_vfscanf.blockAddr code 74) (fall := place_vfscanf.blockAddr code 280) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b280_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 842) (cmpMImm8Effect (π.pc code 842) 5 64 (.sib 4 none 0 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 842) (ForAllInputs (DataLoadPre (π.pc code 842) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 842) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 842) 5 64 (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b280_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 280)) (place_vfscanf.pc code 842)
      [0x48, 0x83, 0x3C, 0x24, 0x00] (o_b280_0 place_vfscanf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 843) := by
  have f0 := (spec_48833C2400 (place_vfscanf.pc code 842)).facts
  have r0 := (spec_48833C2400 (place_vfscanf.pc code 842)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 843) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b280 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 267, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 281, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b280 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 843)
      [0x0F, 0x84, 0x64, 0xFF, 0xFF, 0xFF] (t_b280 place_vfscanf) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x64, 0xFF, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_vfscanf.pc code 843) 4 0xffffff64))
    (fun _ => (jcc_rel32_effect_exact (place_vfscanf.pc code 843) 4 0xffffff64))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_vfscanf.blockAddr code 267) (fall := place_vfscanf.blockAddr code 281) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b281_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 844) (movR32M32LowEffect (π.pc code 844) 1 (.sib 4 none 0 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 844) (ForAllInputs (DataLoadPre (π.pc code 844) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 844) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 844) 1 (.sib 4 none 0 (.d8 0x14))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b281_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 281)) (place_vfscanf.pc code 844)
      [0x8B, 0x4C, 0x24, 0x14] (o_b281_0 place_vfscanf)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 845) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_vfscanf.pc code 844) (ForAllInputs (DataLoadPre (place_vfscanf.pc code 844) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((place_vfscanf.pc code 844) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (place_vfscanf.pc code 844) 1 (.sib 4 none 0 (.d8 0x14)))
      [.gpr 4] [] [.reg 1, .rip] :=
    ((movR32M32LowEffect_footprint (place_vfscanf.pc code 844) 1 (.sib 4 none 0 (.d8 0x14))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x4C, 0x24, 0x14]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_vfscanf.pc code 844) 1 (.sib 4 none 0 (.d8 0x14)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_vfscanf.pc code 844) 1 (.sib 4 none 0 (.d8 0x14)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 845) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b281_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 845) (addR32Imm8Effect (π.pc code 845) 3 1 0x2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 845) (fun s => s.RIP = (π.pc code 845)) (addR32Imm8Effect (π.pc code 845) 3 1 0x2) (Reg.operands [.gpr 1] [])) #v[55]
    (.nil))

theorem instr_b281_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 845)
      [0x83, 0xC1, 0x02] (o_b281_1 place_vfscanf)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 846) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_vfscanf.pc code 845) (fun s => s.RIP = (place_vfscanf.pc code 845)) (addR32Imm8Effect (place_vfscanf.pc code 845) 3 1 0x2)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    ((addR32Imm8Effect_footprint (place_vfscanf.pc code 845) 3 1 0x2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xC1, 0x02]) f1
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_effect_step (place_vfscanf.pc code 845) 0xc1 0x2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_effect_exact (place_vfscanf.pc code 845) 0xc1 0x2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 846) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b281_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 846) (cmpR32Imm8Effect (π.pc code 846) 3 1 0x5) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 846) (cmpR32Imm8Effect (π.pc code 846) 3 1 0x5) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 846) (fun s => s.RIP = (π.pc code 846)) (cmpR32Imm8Effect (π.pc code 846) 3 1 0x5) (Reg.operands [.gpr 1] [])) #v[57]
    (.nil)))

theorem instr_b281_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 846)
      [0x83, 0xF9, 0x05] (o_b281_2 place_vfscanf)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 847) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_vfscanf.pc code 846) (fun s => s.RIP = (place_vfscanf.pc code 846)) (cmpR32Imm8Effect (place_vfscanf.pc code 846) 3 1 0x5)
      [.gpr 1] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_vfscanf.pc code 846) 3 1 0x5).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF9, 0x05]) f2
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_vfscanf.pc code 846) 0xf9 0x5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_vfscanf.pc code 846) 0xf9 0x5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 847) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b281 (_π : Placement) : Body LinuxUser.KernelData 62 :=
  .letOp (n := 62) (.pure (condOp 7)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 262, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 282, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩))

theorem last_b281 (cm blockCode : CodeMap) :
    InstrLast (n := 62) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 847)
      [0x0F, 0x87, 0xF9, 0xFE, 0xFF, 0xFF] (t_b281 place_vfscanf) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x87, 0xF9, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_vfscanf.pc code 847) 7 0xfffffef9))
    (fun _ => (jcc_rel32_effect_exact (place_vfscanf.pc code 847) 7 0xfffffef9))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 62) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_vfscanf.blockAddr code 262) (fall := place_vfscanf.blockAddr code 282) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b282_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 848) (leaR64Effect (π.pc code 848) 6 (.rip (π.rel32 code 33))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 848) (fun s => s.RIP = (π.pc code 848)) (leaR64Effect (π.pc code 848) 6 (.rip (π.rel32 code 33))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b282_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 282)) (place_vfscanf.pc code 848)
      [0x48, 0x8D, 0x35, 0xF4, 0x47, 0x00, 0x00] (o_b282_0 place_vfscanf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 849) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_vfscanf.pc code 848) (fun s => s.RIP = (place_vfscanf.pc code 848)) (leaR64Effect (place_vfscanf.pc code 848) 6 (.rip (place_vfscanf.rel32 code 33)))
      [] [] [.reg 6, .rip] :=
    ((leaR64Effect_footprint (place_vfscanf.pc code 848) 6 (.rip (place_vfscanf.rel32 code 33))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x35, 0xF4, 0x47, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_vfscanf.pc code 848) 0x48 (by kernel_decide) 6 (.rip (place_vfscanf.rel32 code 33)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_vfscanf.pc code 848) 0x48 (by kernel_decide) 6 (.rip (place_vfscanf.rel32 code 33)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 849) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b282_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 849) (movsxdR64M32Effect (π.pc code 849) 4 1 (.sib 6 (some 1) 2 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6, .gpr 1] []) (.reg (.gpr 1))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 849) (ForAllInputs (DataLoadPre (π.pc code 849) (fun s => AddrMode.addr (.sib 6 (some 1) 2 .none) s ((π.pc code 849) + BitVec.ofNat 64 4)) 4)) (movsxdR64M32Effect (π.pc code 849) 4 1 (.sib 6 (some 1) 2 .none)) (Reg.operands [.gpr 6, .gpr 1] [])) #v[55, 1]
    (.nil))

theorem instr_b282_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 849)
      [0x48, 0x63, 0x0C, 0x8E] (o_b282_1 place_vfscanf)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 850) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_vfscanf.pc code 849) (ForAllInputs (DataLoadPre (place_vfscanf.pc code 849) (fun s => AddrMode.addr (.sib 6 (some 1) 2 .none) s ((place_vfscanf.pc code 849) + BitVec.ofNat 64 4)) 4)) (movsxdR64M32Effect (place_vfscanf.pc code 849) 4 1 (.sib 6 (some 1) 2 .none))
      [.gpr 6, .gpr 1] [] [.reg 1, .rip] :=
    ((movsxdR64M32Effect_footprint (place_vfscanf.pc code 849) 4 1 (.sib 6 (some 1) 2 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0x0C, 0x8E]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsxd_r64_m32_effect_step_data (place_vfscanf.pc code 849) 0x48 (by kernel_decide) 1 (.sib 6 (some 1) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsxd_r64_m32_effect_exact_data (place_vfscanf.pc code 849) 0x48 (by kernel_decide) 1 (.sib 6 (some 1) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 850) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b282_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 850) (addR64R64Effect (π.pc code 850) 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 6] []) (.reg (.gpr 1))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 850) (fun s => s.RIP = (π.pc code 850)) (addR64R64Effect (π.pc code 850) 1 6) (Reg.operands [.gpr 1, .gpr 6] [])) #v[57, 55]
    (.nil))

theorem instr_b282_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 850)
      [0x48, 0x01, 0xF1] (o_b282_2 place_vfscanf)
      rmap%[(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 851) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_vfscanf.pc code 850) (fun s => s.RIP = (place_vfscanf.pc code 850)) (addR64R64Effect (place_vfscanf.pc code 850) 1 6)
      [.gpr 1, .gpr 6] [] [.reg 1, .flags, .rip] :=
    ((addR64R64Effect_footprint (place_vfscanf.pc code 850) 1 6).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x01, 0xF1]) f2
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step (place_vfscanf.pc code 850) 0x48 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact (place_vfscanf.pc code 850) 0x48 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 851) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b282 (π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.out (π.pc code 851) (jmpR64Effect 1) (EffectPart.reads (.target) [.gpr 1] []) (.target)) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 851) (ForAllInputs (DataJmpRegPre (π.pc code 851) 1)) (jmpR64Effect 1) (Reg.operands [.gpr 1] [])) #v[59]
    (.terminate (.switchBr ⟨61, by decide⟩ (VM.tableEdges π code [251, 252, 253, 254, 262] (RegMap.args [(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63)))))

theorem last_b282 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 851)
      [0xFF, 0xE1] (t_b282 place_vfscanf) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_vfscanf.pc code 851) (ForAllInputs (DataJmpRegPre (place_vfscanf.pc code 851) 1)) (jmpR64Effect 1)
      [.gpr 1] [] [.rip] :=
    ((jmpR64Effect_footprint (place_vfscanf.pc code 851) 1).facts (ForAllInputs.of_stateOf (DataJmpRegPre.of_stateOf (r := 1) (by lift_reads))))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xFF, 0xE1]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (jmp_r64_effect_step_data (place_vfscanf.pc code 851) 0xe1 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (jmp_r64_effect_exact_data (place_vfscanf.pc code 851) 0xe1 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 61) (InstrLastInside.out (n := 61) f3 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  exact VM.InstrLastInside.jmpTable (n := 62) (ρ' := rmap%[(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (blocks := [251, 252, 253, 254, 262]) f3 r3 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b283_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 852) (testR32R32Effect (π.pc code 852) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 852) (fun s => s.RIP = (π.pc code 852)) (testR32R32Effect (π.pc code 852) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.nil))

theorem instr_b283_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 283)) (place_vfscanf.pc code 852)
      [0x85, 0xED] (o_b283_0 place_vfscanf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 853) := by
  have f0 := (spec_85ED (place_vfscanf.pc code 852)).facts
  have r0 := (spec_85ED (place_vfscanf.pc code 852)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 853) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b283 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 75, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 284, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b283 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 853)
      [0x0F, 0x85, 0x41, 0xF5, 0xFF, 0xFF] (t_b283 place_vfscanf) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x41, 0xF5, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_vfscanf.pc code 853) 5 0xfffff541))
    (fun _ => (jcc_rel32_effect_exact (place_vfscanf.pc code 853) 5 0xfffff541))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_vfscanf.blockAddr code 75) (fall := place_vfscanf.blockAddr code 284) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b284_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 854) (orR32Imm8Effect (π.pc code 854) 3 5 0xff) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 854) (fun s => s.RIP = (π.pc code 854)) (orR32Imm8Effect (π.pc code 854) 3 5 0xff) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b284_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 284)) (place_vfscanf.pc code 854)
      [0x83, 0xCD, 0xFF] (o_b284_0 place_vfscanf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 855) := by
  have f0 := (spec_83CDFF (place_vfscanf.pc code 854)).facts
  have r0 := (spec_83CDFF (place_vfscanf.pc code 854)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 855) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b284 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 75, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b284 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 855)
      [0xE9, 0x39, 0xF5, 0xFF, 0xFF] (t_b284 place_vfscanf) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x39, 0xF5, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_vfscanf.pc code 855) 0xfffff539 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_vfscanf.pc code 855) 0xfffff539 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_vfscanf.blockAddr code 75) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b285_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 856) (xorR32R32Effect (π.pc code 856) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 856) (fun s => s.RIP = (π.pc code 856)) (xorR32R32Effect (π.pc code 856) 2 2 2) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b285_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 285)) (place_vfscanf.pc code 856)
      [0x31, 0xD2] (o_b285_0 place_vfscanf)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 857) := by
  have f0 := (spec_31D2 (place_vfscanf.pc code 856)).facts
  have r0 := (spec_31D2 (place_vfscanf.pc code 856)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 857) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b285_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 857) (movR64Imm32Effect (π.pc code 857) 1 0xffffffff) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 857) (fun s => s.RIP = (π.pc code 857)) (movR64Imm32Effect (π.pc code 857) 1 0xffffffff) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b285_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 857)
      [0x48, 0xC7, 0xC1, 0xFF, 0xFF, 0xFF, 0xFF] (o_b285_1 place_vfscanf)
      rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 858) := by
  have f1 := (spec_48C7C1FFFFFFFF (place_vfscanf.pc code 857)).facts
  have r1 := (spec_48C7C1FFFFFFFF (place_vfscanf.pc code 857)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 858) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b285_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 858) (xorR32R32Effect (π.pc code 858) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 858) (fun s => s.RIP = (π.pc code 858)) (xorR32R32Effect (π.pc code 858) 2 6 6) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b285_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 858)
      [0x31, 0xF6] (o_b285_2 place_vfscanf)
      rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 859) := by
  have f2 := (spec_31F6 (place_vfscanf.pc code 858)).facts
  have r2 := (spec_31F6 (place_vfscanf.pc code 858)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 859) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b285_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 859) (movR64R64Effect (π.pc code 859) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 62) (.exec (π.pc code 859) (fun s => s.RIP = (π.pc code 859)) (movR64R64Effect (π.pc code 859) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b285_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 859)
      [0x4C, 0x89, 0xFF] (o_b285_3 place_vfscanf)
      rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 860) := by
  have f3 := (spec_4C89FF (place_vfscanf.pc code 859)).facts
  have r3 := (spec_4C89FF (place_vfscanf.pc code 859)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 860) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b285 (π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.out (π.pc code 860) (callEffect (fun _ => (π.sym "__intscan")) (π.pc code 861)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 860) (ForAllInputs (DataPushPre (π.pc code 860))) (callEffect (fun _ => (π.sym "__intscan")) (π.pc code 861)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 861⟩) #v[]
    (.terminate (.call ⟨.fn "__intscan", RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 286, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))

theorem last_b285 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 860)
      [0xE8, 0x08, 0x09, 0x00, 0x00] (t_b285 place_vfscanf) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_vfscanf.pc code 860) (ForAllInputs (DataPushPre (place_vfscanf.pc code 860))) (callEffect (fun _ => (place_vfscanf.sym "__intscan")) (place_vfscanf.pc code 861))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_vfscanf.pc code 860) (place_vfscanf.sym "__intscan") (place_vfscanf.pc code 861)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x08, 0x09, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_vfscanf.pc code 860) 0x908 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_vfscanf.pc code 860) 0x908 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 63) (InstrLastInside.out (n := 63) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.sym "__intscan") f4 r4 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 65) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b286_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 861) (movR64R64Effect (π.pc code 861) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 861) (fun s => s.RIP = (π.pc code 861)) (movR64R64Effect (π.pc code 861) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b286_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 286)) (place_vfscanf.pc code 861)
      [0x48, 0x89, 0xC2] (o_b286_0 place_vfscanf)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 862) := by
  have f0 := (spec_4889C2 (place_vfscanf.pc code 861)).facts
  have r0 := (spec_4889C2 (place_vfscanf.pc code 861)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 862) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b286_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 862) (movR64M64Effect (π.pc code 862) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 862) (ForAllInputs (DataLoadPre (π.pc code 862) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 862) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 862) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b286_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 862)
      [0x49, 0x8B, 0x47, 0x08] (o_b286_1 place_vfscanf)
      rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 863) := by
  have f1 := (spec_498B4708 (place_vfscanf.pc code 862)).facts
  have r1 := (spec_498B4708 (place_vfscanf.pc code 862)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 863) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b286_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 863) (subR64M64Effect (π.pc code 863) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[57, 15]
    (.letOp (n := 60) (.exec (π.pc code 863) (ForAllInputs (DataLoadPre (π.pc code 863) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 863) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 863) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[57, 15]
    (.nil))

theorem instr_b286_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 863)
      [0x49, 0x2B, 0x47, 0x58] (o_b286_2 place_vfscanf)
      rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 864) := by
  have f2 := (spec_492B4758 (place_vfscanf.pc code 863)).facts
  have r2 := (spec_492B4758 (place_vfscanf.pc code 863)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 864) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b286_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 864) (addR64M64Effect (π.pc code 864) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[59, 15]
    (.letOp (n := 62) (.out (π.pc code 864) (addR64M64Effect (π.pc code 864) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[59, 15]
    (.letOp (n := 63) (.exec (π.pc code 864) (ForAllInputs (DataLoadPre (π.pc code 864) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 864) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 864) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[59, 15]
    (.nil)))

theorem instr_b286_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 864)
      [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b286_3 place_vfscanf)
      rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 865) := by
  have f3 := (spec_490387C8000000 (place_vfscanf.pc code 864)).facts
  have r3 := (spec_490387C8000000 (place_vfscanf.pc code 864)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_vfscanf.pc code 865) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b286 (_π : Placement) : Body LinuxUser.KernelData 64 :=
  .letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 74, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 287, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩))

theorem last_b286 (cm blockCode : CodeMap) :
    InstrLast (n := 64) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_vfscanf.pc code 865)
      [0x0F, 0x84, 0x02, 0xF5, 0xFF, 0xFF] (t_b286 place_vfscanf) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x02, 0xF5, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_vfscanf.pc code 865) 4 0xfffff502))
    (fun _ => (jcc_rel32_effect_exact (place_vfscanf.pc code 865) 4 0xfffff502))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 64) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_vfscanf.blockAddr code 74) (fall := place_vfscanf.blockAddr code 287) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b287 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 280, RegMap.args (entryMap (live 287)) 55⟩)

theorem last_b287 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) (entryMap (live 287)) (place_vfscanf.pc code 866)
      [0xEB, 0x98] (t_b287 place_vfscanf) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x98])
    (fun hl => (jmp_rel8_effect_step_data (place_vfscanf.pc code 866) 0x98 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_vfscanf.pc code 866) 0x98 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_vfscanf.blockAddr code 280) (by kernel_rfl) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.vfscanf
